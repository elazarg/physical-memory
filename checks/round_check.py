"""Finite witnesses for ROUND and the single-order comparison in RESOLUTION."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, lcm

import numpy as np
from sympy import Matrix

import closed_check as closed
from tides_check import realize

# The row order and the choice of signs determine every pair, independently of geometry.
ROWS = [('x1', ()), ('y1', ('x1',)), ('x2', ('y1',)), ('y2', ('x1', 'x2')),
        ('x3', ('y1', 'y2')), ('y3', ('x1', 'x2', 'x3')),
        ('x4', ('y1', 'y2', 'y3')), ('y4', ('x1', 'x2', 'x3'))]
LABELS = [(row, signs) for row, partners in ROWS for signs in product((-1, 1), repeat=len(partners))
          if row[1] != '4' or 1 in signs]


def comparisons():
    """Ordered pairs of indices in the 35-event poset."""
    partners = dict(ROWS)
    hits = set()
    assert len(LABELS) == 35
    for i, j in combinations(range(len(LABELS)), 2):
        a, _ = LABELS[i]
        b, signs = LABELS[j]
        if a in partners[b] and signs[partners[b].index(a)] == 1:
            hits.add((i, j) if a[0] == 'x' else (j, i))
    assert len(hits) == 133
    assert all(LABELS[i][0][0] == 'x' and LABELS[j][0][0] == 'y' for i, j in hits)
    for j, (name, _) in enumerate(LABELS):
        if name[0] == 'y':
            assert any(a[0] == 'x' and (i, j) not in hits for i, (a, _) in enumerate(LABELS))
    return hits


def leading_term():
    """The coefficients of the leading term for nonconstant curvature."""
    def coefficients(z):
        y = np.array([(1, np.sqrt(1+h*h), h) for h in z]).T
        b = np.linalg.svd(y)[2][-1]
        assert np.abs(y @ b).max() < 1e-12
        return -b/b[3]
    z = np.array([-1, 0, 1, 2])
    beta = (2*np.sqrt(2)+np.sqrt(5)-3)/(2*np.sqrt(2)-2)
    b = coefficients(z)
    assert np.allclose(b, (beta-2, 3-2*beta, beta, -1))
    assert np.isclose(b @ z**2, 2*beta-6) and b @ z**2 < -1
    # Symmetric marks give no information at this order.
    z = np.array([-2, -1, 1, 2])
    assert np.isclose(coefficients(z) @ z**2, 0)
    print(f'Leading term: sum of b z^2 is {2*beta-6:.4f}, and zero for symmetric marks')


def curved(hits):
    """Numerical comparison of every pair in an ordinary product with space S² × S¹."""
    turn = np.linalg.qr(np.random.default_rng(1).normal(size=(3, 3)))[0]
    for size in (.4, .2):
        _, copies, defect = realize(closed.figure(size, turn), ROWS, ('x4', 'y4'),
                                    closed.gap, closed.metric, .2)
        assert defect < 0
        events = [copies[name][signs] for name, signs in LABELS]
        margins = [closed.gap(a, b) * (1 if (i, j) in hits else -1)
                   for i, a in enumerate(events) for j, b in enumerate(events) if i != j]
        assert min(margins) > 1e-12, min(margins)
        print(f'Sphere times circle, size {size}: least directed margin {min(margins):.2g}')


def clock():
    """One clock on the unit circle times two long directions, in exact rational coordinates."""
    # Work in the square's frame. The first period has direction (s,0,c).
    s, c = F(200, 10001), F(9999, 10001)
    rho, b = F(1, 1000), F(1, 500)
    assert s*s+c*c == 1
    z = (F(1, 2) - (rho+b)*s + 2*rho*b)/c
    t2 = z*z + (rho-b)**2 + b*b
    # A rational approximation is enough. Every final inequality is checked exactly below.
    precision = 10**80
    t = F(isqrt(int(t2*precision**2)), precision)
    # Gradients in spatial coordinates at y4. Only x1 uses a translated lift.
    inverse = Matrix([[s-rho-b, -b, c-z], [rho-b, -b, -z], [-b, rho-b, -z]]).inv()
    vertices = [(-1, 0), (1, 0), (0, 1), (0, -1)]
    # Later rows are moved more, so their comparisons survive all earlier rows.
    steps = {name: F(1, 10**(12+7*k)) for k, (name, _) in enumerate(reversed(ROWS))}
    points = []
    for name, signs in LABELS:
        step = steps[name]
        a1, a2, a3 = signs + (0,)*(3-len(signs))
        if name[0] == 'x':
            x, y = vertices[int(name[1])-1]
            u = 4*a2 - 2*(a1+a3)
            radius = rho + step*(-u-a2)
            point = (step*u, radius*x - 3*step*u*y, radius*y + 3*step*u*x,
                     step*F(2*(a3-a1), 3))
        elif name == 'y1':
            point = (rho*5/4, -step*a1, 0, -rho*3/4)
        elif name == 'y2':
            dt = step*(a1+a2)/2
            point = (rho+dt, step*(a2-a1)/2, 2*dt, 0)
        elif name == 'y3':
            dz = -step*2*(a1+a2)/3
            point = (rho*5/4, step*(a2-a1)/2, step*a3+3*dz/4, 3*rho/4+dz)
        else:
            dx, dy, dz = map(F, inverse * Matrix(signs))
            point = (t, b+step*dx, b+step*dy, z+step*dz)
        time, x, y, h = point
        points.append((time+F(1, 200), s*x+c*h, y, c*x-s*h))
    return points


def torus(hits):
    """Build the entire p/q = 1/2 comparison, including its unspecified pairs."""
    inside = clock()
    duration = F(103, 200)
    events = []
    for k in range(4):
        events.append((k*duration, F(k, 2), 0, 0))
        events.extend((k*duration+t, F(k, 2)+x, y, z) for t, x, y, z in inside)
    events.extend([(4*duration, 2, 0, 0), (2*duration, F(1, 2), F(13, 20), F(13, 20))])
    assert len(events) == 146
    # Clear denominators once for all exact comparisons.
    unit = lcm(*(v.denominator for p in events for v in p))
    points = [tuple(int(v*unit) for v in p) for p in events]

    def order(r):
        period = int(r*unit)
        assert period == r*unit
        for coord in (2, 3):
            values = [p[coord] for p in points]
            assert 2*(max(values)-min(values)) < period
        result = set()
        for i, j in combinations(range(len(points)), 2):
            dt, x, y, z = (b-a for a, b in zip(points[i], points[j]))
            x = (x+unit//2) % unit - unit//2
            interval = dt*dt - x*x - y*y - z*z
            assert interval != 0
            if interval > 0:
                result.add((i, j) if dt > 0 else (j, i))
        return result

    full = order(F(7, 5))
    assert full == order(F(2))
    for a in range(0, 144, 36):
        assert all((a, i) in full and (i, a+36) in full for i in range(a+1, a+36))
        assert {(i-a-1, j-a-1) for i, j in full if a < i < a+36 and a < j < a+36} == hits
    for i in (0, 144):
        assert (i, 145) not in full and (145, i) not in full
    print(f'Torus: all {146*145//2} pairs strict, four clocks and two spacelike steps')


if __name__ == '__main__':
    target = comparisons()
    print(f'Order: {len(LABELS)} events, {len(target)} comparisons')
    torus(target)
    leading_term()
    curved(target)
