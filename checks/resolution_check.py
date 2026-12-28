#!/usr/bin/env python3
"""Checks for notes/RESOLUTION.md: the 43-event order over S x (square torus), the comparison
experiment built from it, and the arithmetic of the two bounds."""
from itertools import product
from math import ceil, cos, cosh, exp, floor, lgamma, log, log2, pi, asinh, sin, sinh, sqrt
import random

import numpy as np

SIGNS = list(product((1, -1), repeat=3))


def distance(x, y, r):
    """Distance in R^3/(Z x rZ x rZ)."""
    side = np.array([1, r, r])
    d = (np.asarray(x) - np.asarray(y)) / side
    return float(np.linalg.norm((d - np.round(d)) * side))


def gap(e, f, r):
    """Positive exactly when e is strictly before f."""
    return f[0] - e[0] - distance(e[1], f[1], r)


def figure(r, theta=.01, rho=.004):
    """The exact figure, tilted by theta against the loop, with its spread copies."""
    loop = np.array([1., 0, 0])
    e3 = np.array([cos(theta), sin(theta), 0])
    e1 = np.array([sin(theta), -cos(theta), 0])
    e2 = np.array([0., 0, 1])
    angles = [.4, -.7, 1.1, pi - .3]                # the last has the least loop coordinate
    xs = [(0., rho * (cos(a) * e1 + sin(a) * e2)) for a in angles]
    ys = [(rho * cosh(h), rho * sinh(h) * e3) for h in (-.8, 0., .9)]
    lo, hi = cos(angles[3]), min(map(cos, angles[:3]))
    assert lo < hi
    eta = asinh((.5 + rho * sin(theta) * (lo + hi) / 2) / (rho * cos(theta)))
    z = (rho * cosh(eta), rho * sinh(eta) * e3)
    # every pair but (x4, z) is a contact, and x4 reaches z the other way round
    for x in xs:
        for y in ys:
            assert abs(gap(x, y, r)) < 1e-13
    for x in xs[:3]:
        assert abs(gap(x, z, r)) < 1e-13
    assert gap(xs[3], z, r) > 1e-6
    assert loop @ (z[1] - xs[3][1]) > .5 > max(loop @ (z[1] - x[1]) for x in xs[:3])

    def spread(p, others, scale):
        """Copies of p on all sides of the cones of three events."""
        grad = []
        for q in others:
            v = q[1] - p[1]
            v = v - np.array([1, r, r]) * np.round(v / np.array([1, r, r]))
            s = 1 if q[0] > p[0] else -1             # s: p is before q
            # derivative of (elapsed time - distance) in p
            grad.append(np.concatenate([[-s], v / np.linalg.norm(v)]))
        move = np.linalg.pinv(np.array(grad))
        assert np.linalg.matrix_rank(np.array(grad), tol=1e-6) == 3
        out = {}
        for s in SIGNS:
            d = move @ (scale * np.array(s, float))
            out[s] = (p[0] + d[0], p[1] + d[1:])
        return out

    zs = spread(z, xs[:3], 1e-8)
    xss = [spread(x, ys, 1e-10) for x in xs]
    return xss, ys, zs


def satisfied(xss, ys, zs, r):
    tol = 1e-12
    for i, copies in enumerate(xss):
        for s, x in copies.items():
            for j, y in enumerate(ys):
                g = gap(x, y, r)
                assert (g > tol) if s[j] > 0 else (g < -tol and gap(y, x, r) < -tol)
            for u, z in zs.items():
                g = gap(x, z, r)
                want = i == 3 or u[i] > 0
                assert (g > tol) if want else (g < -tol and gap(z, x, r) < -tol)


def clock(r):
    """Strict bottom at (0,0) and top opposite along the loop, a little over half a turn later."""
    xss, ys, zs = figure(r)
    satisfied(xss, ys, zs, r)
    inner = [e for c in xss for e in c.values()] + ys + list(zs.values())
    assert len(inner) == 43
    start = .01
    inner = [(t + start, x) for t, x in inner]
    top = (.52, np.array([.5, 0, 0]))
    assert all(gap((0, np.zeros(3)), e, r) > 0 and gap(e, top, r) > 0 for e in inner)


def comparison():
    """The impossible direction is arithmetic, the other one a schedule."""
    for r in (1, 1.3, 2):
        diam = sqrt(1 + 2 * r * r) / 2
        far = distance((0, 0, 0), (.5, r / 2, r / 2), r)
        assert abs(far - diam) < 1e-12
        for q in range(1, 40):
            for p in range(1, q):
                possible = 1 / (2 * diam) < p / q
                if possible:
                    total = (q + 2 * p * diam) / 2
                    assert total / (2 * q) > .5 and total / (2 * p) < diam
                else:
                    assert 2 * p * diam <= q


def constants():
    u = lambda r: 1 / sqrt(1 + 2 * r * r)
    rng = random.Random(0)
    for _ in range(100000):
        r, s = sorted((rng.uniform(1, 2), rng.uniform(1, 2)))
        if s - r < 1e-7:
            continue
        assert u(r) - u(s) >= 4 / 27 * (s - r) * (1 - 1e-7)
        q = ceil(1 / (u(r) - u(s)))
        p = floor(q * u(r))
        assert 0 < p < q and u(s) < p / q <= u(r)
        assert 88 * q + 2 * p <= 90 * ceil(27 / (4 * (s - r)))
        # the diagonal map stretches the long sides less than it shrinks the short one
        assert 1 <= s * u(s) / (r * u(r)) * (1 + 1e-12) and s * u(s) / (r * u(r)) <= u(r) / u(s)


def cells():
    """Exponent of the Warren bound divided by n!, against 3 n log n."""
    for n in (10, 100, 1000, 10 ** 5, 10 ** 8):
        k, m = 4 * n + 1, 14 * n * (n - 1) + 6 * n
        exponent = (k * log(8 * exp(1) * m / k) - lgamma(n + 1)) / log(2)
        assert exponent < 3 * n * log2(n) + 28 * n + 7 * log2(n)


if __name__ == '__main__':
    for r in (1, 1.37, 2):
        clock(r)
    print('43 events fit just over half a turn of the loop, for three tori')
    comparison()
    constants()
    cells()
    print('comparison experiment, constants and cell count agree with the text')
