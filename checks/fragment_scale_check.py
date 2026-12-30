"""Finite numerical examples for FRAGMENT-SCALE.md, using 80 decimal digits."""
from random import Random

import mpmath as mp

from fragment_check import gram, point, signature, table_of


def ambiguity(d, scale):
    k = mp.mpf(2)*(d-1)/d
    h, p = mp.mpf(2), mp.mpf(4)
    a = 2*mp.asinh(mp.sinh(h)/mp.sqrt(k))

    def b(x):
        return mp.acosh(mp.cosh(h)*mp.cosh(x))

    def radius(s):
        return mp.asinh(mp.sqrt(k)*mp.sinh(s*a/2))

    def axis(s, x):
        return mp.acosh(mp.cosh(s*b(x))/mp.cosh(radius(s)))

    def error(s, q):
        return axis(s, p)+axis(s, q)-s*(p-q)

    def table(q):
        def distance(i, j):
            if i == j:
                return 0
            if j < d:
                return a
            if i < d:
                return b(p if j == d else q)
            return p-q
        return [[distance(min(i, j), max(i, j)) for i in range(d+2)] for j in range(d+2)]

    left, right = -p if d > 2 else mp.mpf(0), p
    assert error(scale, left) < 0 < error(scale, right)
    for _ in range(240):
        mid = (left+right)/2
        if error(scale, mid) < 0:
            left = mid
        else:
            right = mid
    q = (left+right)/2
    assert abs(error(scale, q)) < mp.mpf('1e-65')
    r = table(q)
    for s in [1, scale]:
        assert signature(r, s) == (1, d, 1)
        # Realize as two axial points and d vertices orthogonal to the axis.
        f, g = (p, q) if s == 1 else (axis(s, p), -axis(s, q))
        assert abs((f-g)-s*(p-q)) < mp.mpf('1e-65')
        assert abs(1+d*mp.sinh(radius(s))**2/(d-1)-mp.cosh(s*a)) < mp.mpf('1e-60')
        for old, new in [(p, f), (q, g)]:
            assert abs(mp.cosh(radius(s))*mp.cosh(new)-mp.cosh(s*b(old))) < mp.mpf('1e-53')
    low, high = scale-mp.mpf('.001'), scale+mp.mpf('.001')
    assert error(low, q)*error(high, q) < 0
    assert mp.det(gram(r, low))*mp.det(gram(r, high)) < 0
    return q


def split_triangle(rng):
    a, b, c = [point(rng, 2, 2) for _ in range(3)]
    r = table_of([a, b, c])
    u = mp.mpf(rng.uniform(.02, .98))
    v = 1-u

    def split(s):
        total = s*r[0][2]
        return mp.acosh((mp.sinh(v*total)*mp.cosh(s*r[0][1])
                         + mp.sinh(u*total)*mp.cosh(s*r[1][2]))/mp.sinh(total))

    x = [(mp.sinh(v*r[0][2])*y+mp.sinh(u*r[0][2])*z)/mp.sinh(r[0][2])
         for y, z in zip(a, c)]
    assert abs(table_of([b, x])[0][1]-split(1)) < mp.mpf('1e-72')
    for s in [mp.mpf('1.01'), 2, 5]:
        assert split(s) < s*split(1)


def doubled(rng, d):
    points = [point(rng, d, 1) for _ in range(d+2)]
    r = table_of([[mp.mpf(1)]+[mp.mpf(0)]*d]+points)
    g = gram(r, 2)
    v = mp.matrix([x[1:] for x in points])
    t = mp.diag([x[0] for x in points])
    s = v*v.T
    w = mp.matrix([s[i, i] for i in range(d+2)])
    b = g[1:, :1]*g[:1, 1:]-g[1:, 1:]
    assert mp.norm(b-4*t*s*t-2*w*w.T+2*mp.matrix(
        [[a*a for a in row] for row in s.tolist()])) < mp.mpf('1e-68')
    rows = mp.matrix([row+[x] for row, x in zip((t*v).tolist(), w)])
    coeff = mp.matrix(list(mp.lu_solve(rows[:d+1, :].T, -rows[d+1:, :].T))+[1])
    value = (coeff.T*b*coeff)[0]
    assert value < 0
    assert mp.almosteq(value, -2*mp.norm(v.T*mp.diag(list(coeff))*v)**2,
                       rel_eps=mp.mpf('1e-61'))


def main():
    rng = Random(2026)
    for d in range(2, 12):
        for factor in ['1.1', '2', '4']:
            q = ambiguity(d, mp.mpf(factor))
            print(f'd={d}, factor {factor}, signed axial coordinate {mp.nstr(q, 9)}')
        doubled(rng, d)
    for _ in range(100):
        split_triangle(rng)


if __name__ == '__main__':
    main()
