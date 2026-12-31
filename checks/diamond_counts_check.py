"""Exact finite checks for DIAMOND-COUNTS.md."""
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from fractions import Fraction


def arrangements(d):
    # One simplex face has d sites. Independently enumerate tuples that
    # touch the whole face and include a single-site time measurement.
    pairs = list(combinations_with_replacement(range(d), 2))
    for k in range(1, d + 1):
        best = k + 1
        for pattern in combinations_with_replacement(pairs, k):
            mixed = sum(i != j for i, j in pattern)
            if mixed == k or mixed >= best:
                continue
            if len({i for pair in pattern for i in pair}) == d:
                best = mixed
        for b in range(k + 1):
            assert (best <= b) == (2*k >= d + 1 and k + b >= d)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def endpoints(t, x, face):
    # Exact quadratic surds a + sign * sqrt(r2).
    radii2 = [dot(sub(x, c), sub(x, c)) for c in face]
    return ((t, -1, radii2[0]), (t, 1, radii2[0]),
            (t, -1, radii2[1]), (t, 1, radii2[2]))


def recover(e, face):
    # In the basis of two edge vectors and their normal, solve the
    # differences of squared distances before recovering the two lifts.
    assert e[0][1] == -e[1][1] and e[0][2] == e[1][2]
    t = Fraction(e[0][0] + e[1][0], 2)
    assert all(a == t for a, _, _ in e)
    r, s, w = e[0][2], e[2][2], e[3][2]
    c, a, b = face
    u, v = sub(a, c), sub(b, c)
    uu, uv, vv = dot(u, u), dot(u, v), dot(v, v)
    det = uu*vv - uv*uv
    du, dv = Fraction(uu + r - s, 2), Fraction(vv + r - w, 2)
    alpha = (vv*du - uv*dv) / det
    beta = (uu*dv - uv*du) / det
    foot = tuple(o + alpha*i + beta*j for o, i, j in zip(c, u, v))
    normal = tuple(u[i-2]*v[i-1] - u[i-1]*v[i-2] for i in range(3))
    h2 = (r - dot(sub(foot, c), sub(foot, c))) / dot(normal, normal)
    h = Fraction(isqrt(h2.numerator), isqrt(h2.denominator))
    assert h*h == h2
    return t, {tuple(o + sign*h*i for o, i in zip(foot, normal)) for sign in (-1, 1)}


if __name__ == '__main__':
    for d in range(2, 7):
        arrangements(d)
    sites = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for x in product(range(-2, 3), repeat=3):
        for face in combinations(sites, 3):
            data = endpoints(-3, x, face)
            time, points = recover(data, face)
            assert time == -3 and x in points
            assert all(endpoints(time, p, face) == data for p in points)
    print('Endpoint budgets in dimensions 2 through 6 and 500 tetrahedral reconstructions.')
