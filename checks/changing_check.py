"""Exact calculations for notes/CHANGING.md. Run with ./check.sh changing."""
from functools import cache
from itertools import combinations, product

import sympy as sp


def product_curvature():
    """Compute from the metric in coordinates t, x, u, v on R x S^1 x S^2."""
    t, x, u, v = coords = sp.symbols("t x u v", real=True)
    a = sp.Function("a", positive=True)(t)
    g = sp.diag(-1, a**2, 1, sp.sin(u)**2)
    indices = range(4)

    @cache
    def gamma(i, j, k):
        return sp.simplify((g[i, j].diff(coords[k]) + g[i, k].diff(coords[j])
                            - g[j, k].diff(coords[i])) / (2 * g[i, i]))

    @cache
    def riemann(i, j, k, l):
        value = gamma(i, l, j).diff(coords[k]) - gamma(i, k, j).diff(coords[l])
        value += sum(gamma(i, k, m) * gamma(m, l, j)
                     - gamma(i, l, m) * gamma(m, k, j) for m in indices)
        return sp.trigsimp(sp.expand_trig(value))

    ric = sp.Matrix(4, 4, lambda j, l: sum(riemann(i, j, i, l) for i in indices))
    scalar = sum(ric[i, i] / g[i, i] for i in indices)
    curvature = a.diff(t, 2) / a
    mixed = g.inv() * (ric - scalar * g / 2)
    assert (mixed - sp.diag(-1, -1, -curvature, -curvature)).applyfunc(sp.simplify).is_zero_matrix

    # On bivectors the two factor planes have one eigenvalue,
    # the four mixed planes another. Check even the off-diagonal entries.
    planes = list(combinations(indices, 2))
    contraction = 0
    for (i, j), (k, l) in product(planes, repeat=2):
        w = g[i, i] * riemann(i, j, k, l)
        w -= (g[i, k]*ric[j, l] + g[j, l]*ric[i, k]
              - g[i, l]*ric[j, k] - g[j, k]*ric[i, l]) / 2
        w += scalar * (g[i, k]*g[j, l] - g[i, l]*g[j, k]) / 6
        coefficient = sp.Rational(1, 3) if (i, j) in [(0, 1), (2, 3)] else -sp.Rational(1, 6)
        expected = coefficient * (1 + curvature) if (i, j) == (k, l) else 0
        assert sp.simplify(w / (g[i, i] * g[j, j]) - expected) == 0
        if (i, j) == (k, l):
            contraction += 4*(w / (g[i, i] * g[j, j]))**2
    assert sp.simplify(contraction - sp.Rational(4, 3)*(1 + curvature)**2) == 0
    print("Einstein tensor and all 36 Weyl entries for an arbitrary positive scale factor")


def two_frequencies():
    x, y = sp.symbols("x y", real=True)  # cosines of the two angles
    c = sp.Rational(2, 43)

    def second(z):
        return 2*z**2 - 1  # double-angle cosine

    def b(z):
        return z + second(z)/4

    a = 1 + c * (b(x) + b(y))
    modes = [(x, 4), (y, 8)]
    # Second derivative in time, by the chain rule.
    dd = sum(h * ((1-z**2)*a.diff(z, 2) - z*a.diff(z)) for z, h in modes)
    plus = c * sum((h-1)*(1-z) + (h-sp.Rational(1, 4))*(1-second(z)) for z, h in modes)
    assert sp.expand(a + dd - plus) == 0
    assert a.subs({x: 1, y: 1}) == sp.Rational(48, 43)
    # Each term after the constant is a square or a nonnegative multiple
    # of 1+z or 1+cos(2 angle) on the square [-1,1]^2.
    lower = sp.Rational(11, 43)
    minus = lower + c * sum(2*h*(z+sp.Rational(1, 4))**2
                            + (1+z) + (1+second(z))/4 for z, h in modes)
    assert sp.expand(a - dd - minus) == 0
    print("Exact certificates for a + a'' >= 0 and a - a'' >= 11/43")

    # p + q sqrt(2) = (3 + 2 sqrt(2))^j gives a shift by pi q/2
    # fixing the first angle, placing the second within pi/(p+q sqrt(2))
    # of a half-turn. All arithmetic is integral.
    p, q = 1, 0
    for _ in range(12):
        p, q = 3*p + 4*q, 2*p + 3*q
        assert p*p - 2*q*q == 1 and p % 2 and not q % 2
    assert p > 10**8
    print("12 exact half-turn approximants, last phase error below pi/10^8")


def finite_tables():
    for n in range(1, 9):
        for i, j in product(range(2**n), repeat=2):
            if i == j:
                continue
            distance = n * (i ^ j).bit_count()
            dt = (n+1) * (j.bit_count() - i.bit_count())
            assert dt != distance and (dt > distance) == (i & j == i)
    print("Hamming tables through 8 labels have the required strict signs")


if __name__ == "__main__":
    product_curvature()
    two_frequencies()
    finite_tables()
