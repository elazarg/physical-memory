"""Finite witnesses for ROUND and the single-order comparison in RESOLUTION."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, lcm

import numpy as np
from sympy import Matrix, simplify, sqrt

import closed_check as closed
from tides_check import realize, solve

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


def program_counts(hits):
    """Count the tests by adding one comparison and closing under transitivity."""
    events = range(len(LABELS))
    sources = {i for i, (name, _) in enumerate(LABELS) if name.startswith('x')}
    targets = set(events) - sources

    def partner(i):
        name, signs = LABELS[i]
        if name != 'x4':
            return LABELS.index(('y4', signs + (1,) + (-1,)*(2-len(signs))))
        k = max(j for j, sign in enumerate(signs, 1) if sign == 1)
        return LABELS.index((f'y{k}', signs[:k]))

    matching = {(i, partner(i)) for i in sources}
    assert matching <= hits and len({j for _, j in matching}) == len(sources) == 14
    reaches = hits - matching
    # Adding i < j forces every predecessor of i below every successor of j.
    extra = {}
    for i, j in product(events, repeat=2):
        if i == j or (i, j) in hits or (j, i) in hits:
            continue
        left = {i} | {a for a, b in hits if b == i}
        right = {j} | {b for a, b in hits if a == j}
        extra[i, j] = set(product(left, right)) - hits
    misses = {pair for pair, new in extra.items() if new == {pair}}
    assert all(new & misses for new in extra.values())
    assert len(misses & set(product(sources, targets))) == 161
    assert len(misses & set(product(sources, repeat=2))) == 24
    assert len(misses & set(product(targets, repeat=2))) == 62
    assert (len(reaches), len(misses)) == (119, 247)
    assert 2*len(reaches) + 3*len(misses) == 979
    assert 2*(len(reaches) + len(misses)) == 732
    print(f'Program: {len(matching)} chain pairs, {len(reaches)} arrivals, {len(misses)} misses')


HEIGHTS = (-1, 0, 1, 2)


def leading_term():
    """Find the dependence using all affine coordinates, including time."""
    def weighted_sum(z):
        y = Matrix([(1, sqrt(1+h*h), h) for h in z]).T
        (b,) = y.nullspace()
        b = -b/b[3]
        assert (y*b).applyfunc(simplify).is_zero_matrix
        return simplify(b.dot(Matrix([h*h for h in z])))

    value = weighted_sum(HEIGHTS)
    assert simplify(value + (sqrt(5)-1)*(sqrt(5)-sqrt(2))) == 0
    assert value < 0
    assert weighted_sum((-2, -1, 1, 2)) == 0
    print(f'Exact weighted sum: {value}, zero for symmetric marks')
    return 2*float(value)/3


def square(size):
    """At the equator take e1 along longitude, e2 along the circle and e3 along latitude."""
    xs = [(0, -1, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 0, 0, -1)]
    ys = [(np.sqrt(1+z*z), 0, z, 0) for z in HEIGHTS]
    marks = {f'{side}{i}': size*np.array(p) for side, group in [('x', xs), ('y', ys)]
             for i, p in enumerate(group, 1)}
    # Keep y1,y2,y3 fixed while solving the fifteen contact equations.
    for name in ('x1', 'x2', 'x3', 'x4', 'y4'):
        other = 'y' if name.startswith('x') else 'x'
        partners = [marks[f'{other}{i}'] for i in (1, 2, 3)]
        marks[name], _ = solve(marks[name], partners, closed.gap)
    for i, j in product(range(1, 5), repeat=2):
        if (i, j) != (4, 4):
            assert abs(closed.gap(marks[f'x{i}'], marks[f'y{j}'])) < 1e-12
    return marks


def spread_and_check(marks, hits):
    """Test every directed comparison after replacing the contacts by strict signs."""
    _, copies, defect = realize(marks, ROWS, ('x4', 'y4'), closed.gap, closed.metric, .2)
    assert defect < 0
    events = [copies[name][signs] for name, signs in LABELS]
    margin = min(closed.gap(a, b) * (1 if (i, j) in hits else -1)
                 for i, a in enumerate(events) for j, b in enumerate(events) if i != j)
    assert margin > 1e-12, margin
    return margin


def curved(hits):
    """S² × S¹ has K13 = 1 and K23 = 0 in the frame of square()."""
    expected = leading_term()
    error = np.inf
    for size in (.2, .1, .05, .025):
        marks = square(size)
        x, y = marks['x4'], marks['y4']
        # The note measures squared intervals in units of size² before dividing by size².
        coefficient = ((y[0]-x[0])**2 - closed.far(x, y)**2) / size**4
        assert coefficient < 0 and abs(coefficient-expected) < error
        error = abs(coefficient-expected)
        margin = spread_and_check(marks, hits)
        print(f'Square, size {size}: coefficient {coefficient:.6f}, least margin {margin:.2g}')
    assert error < .001

    # Keep the independent nonsymmetric examples used in CLOSED.
    turn = np.linalg.qr(np.random.default_rng(1).normal(size=(3, 3)))[0]
    for size in (.4, .2):
        margin = spread_and_check(closed.figure(size, turn), hits)
        print(f'Rotated figure, size {size}: least margin {margin:.2g}')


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
    program_counts(target)
    torus(target)
    curved(target)
