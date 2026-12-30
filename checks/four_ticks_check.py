"""Symbolic identities and finite tests for FOUR-TICKS.md and TICK-COST.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import acos, atan, cos, floor, isclose, pi, sin
from random import Random

import sympy as sp
from z3 import Or, Reals, SolverFor, sat, unsat


def chart():
    # Inverse Minkowski chart with the pole at the last spatial axis.
    g = sp.diag(-1, -1, 1, 1, 1)

    def lift(t, x, y):
        a = (t**2-x**2-y**2)
        return sp.Matrix([(1-a)/2, t, x, y, (1+a)/2])

    t, x, y, u, v, w = sp.symbols('t x y u v w')
    p, q = lift(t, x, y), lift(u, v, w)
    assert p[0]+p[4] == 1
    assert sp.expand(p.dot(g*p)) == 0
    assert sp.expand(2*p.dot(g*q) - (t-u)**2 + (x-v)**2 + (y-w)**2) == 0
    # Norm and future direction of the vector in the outer derivative.
    a, b, c = sp.symbols('a b c')  # u^2, w^2, <u,w>
    assert sp.cancel(a/a**2 + b/b**2 - 2*c/(a*b) - (a+b-2*c)/(a*b)) == 0
    assert sp.cancel(c/a-b/b - (c-a)/a) == 0
    print('Minkowski chart, null lifts and time direction of the outer derivative')


def triples():
    # The time circle parametrized by the tangent of the half-angle.
    g = sp.diag(-1, -1, 1)

    def ray(t):
        return sp.Matrix([1-t*t, 2*t, 1+t*t])

    def basis(seq):
        return sp.Matrix.hstack(*(ray(t) for t in seq))

    triples = list(combinations([-6, -1, 0, 1, 3, 10], 3))
    for i, a in enumerate(triples):
        p = basis(a)
        q = basis(triples[-1-i])
        u, v = p.T*g*p, q.T*g*q
        h, j, k = [u[x, y]/v[x, y] for x, y in [(0, 1), (0, 2), (1, 2)]]
        r = sp.sqrt(h*j/k)
        scales = sp.diag(r, h/r, j/r)
        assert all(s > 0 for s in scales.diagonal())
        mat = q*scales*p.inv()
        assert mat.T*g*mat == g and mat.det() == 1
        assert mat*p == q*scales
    print(f'{len(triples)} exact maps matching three ticks on the pole circle')


def inequalities():
    # Write forces A_i < Q_i. Read forces Q_i < A_i.
    a = Reals('a0 a1 a2 a3')
    q = Reals('q0 q1 q2 q3')
    for first in [a, q]:
        second = q if first is a else a
        s = SolverFor('QF_LRA')
        for row in [a, q]:
            for i in range(3):
                s.add(row[i] < row[i+1])
        expected = []
        for i in range(4):
            left, right = (first, second) if i % 2 == 0 else (second, first)
            s.add(left[i] < right[i])
            expected.extend((left[i], right[i]))
        assert s.check() == sat
        s.add(Or(*(x >= y for x, y in zip(expected, expected[1:]))))
        assert s.check() == unsat

    # Exact evaluation on rational timelike chains. Allow changes of
    # spatial direction at every step, including almost-null steps.
    def h(row):
        def gap(i, j):
            dt, dx, dy = (x-y for x, y in zip(row[j], row[i]))
            assert dt > 0 and dt**2 > dx**2+dy**2
            return dt**2-dx**2-dy**2
        return F(gap(0, 1)*gap(2, 3), gap(0, 2)*gap(1, 3))

    rng = Random(624)
    for _ in range(1000):
        chain = [(0, 0, 0)]
        for i in range(7):
            t, x, y = chain[-1]
            dx, dy = rng.randint(-99, 99), rng.randint(-99, 99)
            dt = floor((dx*dx+dy*dy)**.5) + rng.choice([1, 2, 500])
            chain.append((t+dt, x+dx, y+dy))
        row = [chain[i] for i in [0, 3, 4, 7]]
        for i, j in enumerate([1, 2, 5, 6]):
            before = h(row)
            row[i] = chain[j]
            assert h(row) < before
    print('Both chains of eight events and 4000 strict cross-ratio inequalities')


def turns():
    # Recover the ordering and gap from a sign table and a *sorted*
    # cross ratio. Test boundary cases at whole, half and third turns.
    permutations = set()
    cases = {F(p, q) for q in range(1, 30) for p in range(1, 5*q+1)}
    for a in sorted(cases):
        times = [i*a for i in range(4)]
        signs = {(i, m): int(times[i] > m)-int(times[i] < m)
                 for i in [1, 2, 3] for m in range(17)}
        exact = [F(m, i) for (i, m), v in signs.items() if v == 0]
        if exact:
            assert set(exact) == {a}
            continue
        shifts = [0] + [max(m for m in range(17) if signs[i, m] > 0)
                        for i in [1, 2, 3]]
        t = [x-k for x, k in zip(times, shifts)]
        assert all(0 <= x < 1 for x in t)
        for i, j in combinations(range(4), 2):
            assert (t[i] < t[j]) == (signs[j-i, shifts[j]-shifts[i]] > 0)
        order = sorted(range(4), key=t.__getitem__)
        permutations.add(tuple(order))
        # Ptolemy in sorted order gives all three products up to scale.
        def chord(i, j):
            return 2*sin(pi*float(t[order[j]]-t[order[i]]))

        root = chord(0, 1)*chord(2, 3)/(chord(0, 2)*chord(1, 3))
        assert isclose(1-root, chord(0, 3)*chord(1, 2)/(chord(0, 2)*chord(1, 3)),
                       rel_tol=1e-11)
        products = {}
        for j, r in enumerate([root, 1.0, 1-root], 1):
            products[order[j]] = r
        original = (products[1]/products[2])**2
        assert isclose(original, 1/(16*cos(pi*float(a))**4), rel_tol=1e-11)
        c = (1/(16*original))**.25
        # Side of the half-integer comes from the second gap.
        sign = signs[2, 2*shifts[1]+1]
        assert isclose(c, -sign*cos(pi*float(a-shifts[1])), rel_tol=1e-11)
    assert len(permutations) == 4
    print(f'{len(cases)} spacings up to five turns, all four permutations and exact returns')


def windows():
    # Each choice has a point whose two contacts are in the outer gaps.
    # Use light running in 2+1 dimensions at unit speed.
    slots = [(F(j), F(j)+F(1, 4), F(j)+F(1, 3)) for j in range(4)]
    rows = list(product(*slots))
    for a, b, c, d in rows:
        early, late = (a+b)/2, (c+d)/2
        t, x = (early+late)/2, (late-early)/2
        assert a < t-x < b < c < t+x < d
        assert t-a > x and d-t > x
        assert abs(t-b) < x and abs(t-c) < x

    # Direct product of chords. Try all 81 choices at each scale.
    def invariant(row, radius):
        def chord(i, j):
            return 2*sin(float(row[j]-row[i])/(2*radius))
        return (chord(0, 1)*chord(2, 3)/(chord(0, 2)*chord(1, 3)))**2

    first = (slots[0][0], slots[1][-1], slots[2][0], slots[3][-1])
    previous = None
    for k in range(11, 201):
        scores = [invariant(row, k/20) for row in rows]
        assert rows[scores.index(max(scores))] == first
        if previous is not None:
            assert all(u > v for u, v in zip(previous, scores))
        previous = scores
    print('Four disjoint windows, 81 schedules and 190 radii within one turn')


def sheets():
    # Unit sphere in R^3 and stereographic coordinates, including four
    # timed operations at the pole. The first coordinate is angle time
    # through its tangent half-angle, the second is the sheet number.
    def point(x, y):
        h = 1+x*x+y*y
        return (2*x/h, 2*y/h, (2-h)/h)

    def compare(p, q):
        u, i, x = p
        v, j, y = q
        if (i, u) > (j, v):
            return -compare(q, p)
        if j-i >= 2 or (j > i and v >= u):
            return 1
        if (v-u)*(1+v*u) < 0:
            return 1
        c = 1-2*(v-u)**2/((1+u*u)*(1+v*v))
        return int(sum(a*b for a, b in zip(x, y)) > c)

    def direct(p, q):
        u, i, x = p
        v, j, y = q
        dt = 2*(atan(v)-atan(u)+pi*(j-i))
        dist = acos(sum(a*b for a, b in zip(x, y)))
        assert abs(abs(dt)-dist) > 1e-8
        return int(dt > dist)-int(-dt > dist)

    rng = Random(137)
    count = 0
    for m in range(1, 41):
        z = F(m, 41)
        ticks = [-z, F(0), z, 2*z/(1-z*z)]
        assert all(isclose(atan(x), (i-1)*atan(z), abs_tol=1e-13)
                   for i, x in enumerate(ticks))
        assert [x/z for x in ticks] == [-1, 0, 1, 2/(1-z*z)]
        assert isclose(float((1+z*z)**2/16), 1/(16*cos(atan(z))**4))
        events = [(u, 0, point(F(0), F(0))) for u in ticks]
        for k in range(18):
            sheet = rng.choice([-47, -46, -18, -2, -1, 0, 1, 2, 6, 120])
            u, x, y = [F(rng.randrange(-8000, 8001), 2063) for _ in range(3)]
            events.append((u, sheet, point(x, y)))
        occupied = sorted(set(i for _, i, _ in events))
        shifted = {occupied[0]: 0}
        for i, j in zip(occupied, occupied[1:]):
            shifted[j] = shifted[i]+min(2, j-i)
        copy = [(u, shifted[i]-shifted[0], x) for u, i, x in events]
        assert all(abs(i) <= 2*(len(events)-4) for _, i, _ in copy)
        for i, j in combinations(range(len(events)), 2):
            answer = direct(events[i], events[j])
            assert answer == compare(events[i], events[j]) == compare(copy[i], copy[j])
            assert answer == direct(copy[i], copy[j])
            count += 1
    print(f'{count} comparisons by angles and polynomial signs, before and after sheet compression')


def costs():
    # A timed write and later timed read at the same site. Move the
    # separator radially without changing either issue.
    for i, j in combinations(range(4), 2):
        t, dist = F(i+j, 2), F(j-i, 2)
        assert t-i == dist == j-t
        for n in range(2, 14):
            slack = F(1, 2**n)
            closer = dist-slack/2
            assert t-i > closer and j-t > closer
            assert dist-closer < slack  # still between register events at t +/- slack

    # Worst displacement of two neighboring approximate cuts. Number
    # of comparisons for the balanced tree on N possible intervals.
    for b in range(1, 201):
        n = 2**b+1
        accuracy = F(1, 2**b)
        delta = (accuracy-F(1, n))/3
        assert 0 < F(1, n)-2*delta and F(1, n)+2*delta < accuracy
        assert (n-1).bit_length() == b+1
    # A hypothetical monotone test with an algebraic cutoff in z.
    # Approximate the settings by dyadics with b+6 fractional places.
    # These are checks of the search arithmetic, not a constructed test.
    theta = 2*atan(1/7)
    for b in range(1, 14):
        scale = 2**(b+6)
        n = 2**(b+1)
        previous = 1
        for j in range(1, n):
            q = 1+j/n
            s = round(q*theta*scale)/scale
            assert 0 < s < 1 and abs(s-q*theta) < theta*2**(-b-3)
            cut = s/theta
            assert 0 < cut-previous < 2**(-b)
            previous = cut
        assert 0 < 2-previous < 2**(-b)
    print('Six possible timed ties, 200 interval budgets and 13 grids of dyadic settings')


if __name__ == '__main__':
    chart()
    triples()
    inequalities()
    turns()
    windows()
    sheets()
    costs()
