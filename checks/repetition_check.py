"""Exact calculations used in REPETITION and CHANGING-CONES."""
from functools import cache
from itertools import combinations, product
from math import gcd

import sympy as sp


def frequencies():
    r, x, y = sp.symbols('r x y', real=True)
    c = 2/(11 + 16*r**2)
    modes = ((x, 4), (y, 4*r**2))
    a = 1 + c*sum(z + (2*z**2-1)/4 for z, _ in modes)
    dd = sum(h*((1-z*z)*a.diff(z, 2) - z*a.diff(z)) for z, h in modes)
    pos = c*sum((h-1)*(1-z) + (h-sp.Rational(1, 4))*2*(1-z**2) for z, h in modes)
    neg = (7*r**2-3)/(11+16*r**2) + c*sum(
        2*h*(z+sp.Rational(1, 4))**2 + (1+z) + z**2/2 for z, h in modes)
    assert sp.cancel(a+dd-pos) == 0
    assert sp.cancel(a-dd-neg) == 0
    assert c.subs(r, sp.sqrt(2)) == sp.Rational(2, 43)
    assert sp.cancel(c.diff(r) + 64*r/(11+16*r**2)**2) == 0
    for q in range(1, 65):
        for p in range(q+1, 3*q+1):
            if gcd(p, q) == 1:
                assert {(n*p) % q for n in range(q)} == set(range(q))
    print("Bounds at arbitrary ratio r and shift orbits up to denominator 64")


def generic_jet():
    # Orthonormal-frame computation for a change of R_1212 only.
    # All sectional entries contribute with a positive sign after raising.
    for dim in range(4, 13):
        signs = [-1] + [1]*(dim-1)
        ric = [int(i in [1, 2]) for i in range(dim)]
        schouten = [(sp.Integer(a)-sp.Rational(s, dim-1))/(dim-2)
                    for a, s in zip(ric, signs)]
        entries = {(i, j): int((i, j) == (1, 2)) - signs[i]*schouten[j] - signs[j]*schouten[i]
                   for i, j in combinations(range(dim), 2)}
        assert entries[0, 3] != 0
        assert 4*sum(e**2 for e in entries.values()) == 4*sp.Rational(dim-3, dim-1)
    print("Positive leading Weyl contraction for spatial dimensions 3 through 11")


def cotton():
    """Check all components for a 3D wave and the perturbation in the source."""
    u, v, x, delta = sp.symbols('u v x delta')
    coords = (u, v, x)
    indices = range(3)
    a = sp.Function('a')(v)

    def compute(g):
        inv = g.inv()

        @cache
        def gamma(i, j, k):
            return sum(inv[i, m]*(g[m, j].diff(coords[k]) + g[m, k].diff(coords[j])
                                  - g[j, k].diff(coords[m]))/2 for m in indices)

        def ric(j, k):
            result = sum(gamma(i, j, k).diff(coords[i])-gamma(i, i, j).diff(coords[k])
                         for i in indices)
            return sp.cancel(result + sum(
                gamma(i, i, m)*gamma(m, j, k) - gamma(i, k, m)*gamma(m, i, j)
                for i, m in product(indices, repeat=2)))

        r = sp.Matrix(3, 3, ric)
        s = r - (inv*r).trace()*g/4

        @cache
        def derivative(k, i, j):
            return s[i, j].diff(coords[k]) - sum(
                gamma(m, k, i)*s[m, j]+gamma(m, k, j)*s[i, m] for m in indices)

        return r, {(k, i, j): sp.cancel(derivative(k, i, j)-derivative(i, k, j))
                   for k, i, j in product(indices, repeat=3)}

    g = sp.diag(0, a*x*x, 1)
    g[0, 1] = g[1, 0] = -sp.Rational(1, 2)
    ric, c = compute(g)
    assert ric == sp.diag(0, -a, 0)
    assert not any(c.values())
    _, c = compute(sp.diag(-1, 1+delta*x**3, 1))
    assert c[2, 0, 0].subs(x, 0) == -3*delta/2
    print("Cotton tensor of a 3D wave and the spatial cubic perturbation")


def normal_chart():
    # Add squares and products of covectors that annihilate the radial
    # vector. The resulting Lorentz metric satisfies the normal-coordinate
    # identity exactly and has longitudinal and transverse corrections.
    u, v, z, w = sp.symbols('u v z w', real=True)
    N, rho, t = sp.symbols('N rho t', positive=True)
    X = sp.Matrix([u, v, z, w])
    flat = sp.diag(0, 0, 1, 1)
    flat[0, 1] = flat[1, 0] = -sp.Rational(1, 2)

    def wedge(i, j):
        return X[i]*sp.eye(4)[:, j] - X[j]*sp.eye(4)[:, i]

    def square(f):
        return f*f.T

    d = wedge(1, 2) + wedge(1, 0) + wedge(2, 3)
    e = wedge(1, 3) - wedge(0, 3)
    g = flat + (1+u+v+z)*square(d) - (2+w**2)*square(e)
    assert ((g-flat)*X).applyfunc(sp.expand) == sp.zeros(4, 1)

    def rescale(metric, J, divisor):
        return (J.T * metric.xreplace(dict(zip(X, J*X))) * J / divisor).applyfunc(sp.expand)

    # m = rho^2 N, a = rho N. Both degenerations are regular.
    scaled = rescale(g, sp.diag(N*rho**2, N, N*rho, N*rho), (N*rho)**2)
    assert scaled.subs(N, 0) == flat
    wave = scaled.subs(rho, 0)
    expected = flat + N**2*((1+N*v)*square(wedge(1, 2)) - 2*square(wedge(1, 3)))
    assert wave == expected.applyfunc(sp.expand)
    assert wave != flat and wave[1, 2] != 0 and wave[1, 1] != 0
    assert rescale(wave, sp.diag(t**2, 1, t, t), t**2) == wave
    print("Normal-coordinate identity, both limits and the exact dilation of a curved example")


if __name__ == '__main__':
    frequencies()
    generic_jet()
    cotton()
    normal_chart()
