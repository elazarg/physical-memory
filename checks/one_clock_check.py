"""Rational examples and constraint tests for ONE-CLOCK.md."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from z3 import Abs, If, Or, Q, Real, SolverFor, sat, unsat


def around(x, y, c):
    return min((x-y) % c, (y-x) % c)


def compiler(rng, c):
    # Events are (time,place). The first three are on the stationary clock.
    ticks = [(F(i, 4), F(0)) for i in range(1, 4)]
    events = ticks.copy()
    while len(events) < 10:
        t, x = F(rng.randrange(-60, 128), 61), F(rng.randrange(67), 67)*c
        if all(abs(t-s) != around(x, y, c) for s, y in events):
            events.append((t, x))
    reads, writes, incidence = [], {}, {}
    spacing = F(1, 2**17)
    # Make each block of operations strictly before or after the chosen mark.
    def slot(i, after):
        k = incidence[i, after] = incidence.get((i, after), 0) + 1
        t, x = events[i]
        return t + (k if after else -k)*spacing, x

    for i, j in combinations(range(len(events)), 2):
        if j < len(ticks):
            continue
        if events[i][0] > events[j][0]:
            i, j = j, i
        t, x = events[i]
        s, y = events[j]
        if t+around(x, y, c) < s:
            writes[i, j] = slot(i, True)
            reads.append(((i, j), slot(j, False), 1))
        else:
            for a, b in [(i, j), (j, i)]:
                t0, x0 = slot(a, False)
                writes[a, b] = (t0-spacing/2, x0)
                reads.append(((a, b), (t0, x0), 1))
                reads.append(((a, b), slot(b, True), 0))
    # Only non-padding operations matter. Each register is placed at its sole writer.
    times = []
    for (i, j), (t, x) in writes.items():
        if i < len(ticks) and (j, i) not in writes:
            times.append(t)
    for (i, j), (t, x), bit in reads:
        s, y = writes[i, j]
        assert int(s+around(y, x, c) <= t) == bit
        if (i if bit and (j, i) in writes else j) < len(ticks):
            times.append(t)
    assert len(set(times)) == len(times)
    assert all(0 < t < 1 and (t/spacing).denominator == 1 for t in times)
    return len(reads)


def probes():
    # Two clock intervals around nearby points. The outer event misses the
    # two pairs of probes that force strict inequalities for the inner one.
    for n in range(4, 14):
        e = F(1, 2**n)
        center = F(1, 2)
        x, y = 6*e, 3*e
        a, b, c, d = [center+k*e for k in [-5, -4, 4, 5]]
        assert center-x < a < b < center-y < center+y < c < d < center+x
        # Future cone from the origin in 2+1 dimensions. The two
        # directions can be arbitrarily close to each other.
        p, q = (F(0), e**2), (F(0), -e**2)
        def signed_gap(u, r):
            v = ((1-r*r)/(1+r*r), 2*r/(1+r*r))
            return 1-sum((v[i]-u[i])**2 for i in range(2))

        assert signed_gap(p, e) > 0 > signed_gap(p, -e)
        assert signed_gap(q, -e) > 0 > signed_gap(q, e)

    # A timelike/spacelike table that prevents any causal ordering
    # of p and q, directly in a small flat chart.
    points = {a: [Real(a+str(i)) for i in range(2)] for a in 'pqabcd'}
    def gap(x, y):
        t, a = points[x]
        s, b = points[y]
        return s-t-Abs(b-a)

    solver = SolverFor('QF_LRA')
    solver.add(gap('a', 'b') > 0, gap('b', 'q') >= 0,
               gap('q', 'c') >= 0, gap('c', 'd') > 0,
               gap('a', 'p') <= 0, gap('p', 'd') <= 0)
    assert solver.check() == sat
    solver.add(Or(gap('p', 'q') >= 0, gap('q', 'p') >= 0))
    assert solver.check() == unsat


def circles():
    # Unit time interval. Test all gaps at resolution 1/16 against
    # the original spacelike inequalities, without using the cutoff.
    x, t = Real('x'), Real('t')
    lengths = [F(i, 8) for i in range(1, 17)]
    for c, k in product(lengths, range(1, 15)):
        solver = SolverFor('QF_LRA')
        z = Q(c.numerator, c.denominator)
        solver.add(0 <= x, x < z)
        dist = If(2*x < z, x, z-x)
        solver.add(Abs(t) < dist, Abs(t-Q(k, 16)) < dist)
        assert solver.check() == (sat if F(k, 16) < c else unsat)


def transfer(rng, c, d):
    # Piecewise linear clock change with an exact lift. Smoothness
    # at the two corners is unnecessary for checking the signs.
    def lift(u):
        start, end = F(1, 32), F(31, 32)
        n = (u-start)//c
        r = u-n*c
        tail = (d-end+start)/(c-end+start)
        return n*d + (r if r <= end else end + (r-end)*tail)

    def copy(t, x):
        a, b = lift(t+x), lift(t-x)
        return (a+b)/2, ((a-b)/2) % d

    ticks = [(F(k, 32), F(0)) for k in range(1, 32)]
    assert all(copy(*u) == u for u in ticks)
    points = ticks+[tuple(F(rng.randrange(-400, 400), 37) for _ in range(2))
                   for _ in range(18)]
    for t, x in points:
        assert copy(t, x+c) == copy(t, x)
    def kind(p, q, length):
        dt = q[0]-p[0]
        gap = abs(dt)-around(p[1], q[1], length)
        return (gap > 0)-(gap < 0), (dt > 0)-(dt < 0) if gap >= 0 else 0

    for p, q in combinations(points, 2):
        assert kind(p, q, c) == kind(copy(*p), copy(*q), d)


if __name__ == '__main__':
    random = Random(63)
    total = sum(compiler(random, F(i, 8)) for i in range(1, 25))
    print(f'{total} reads on 24 finite schedules with one timed thread')
    probes()
    circles()
    for source, target in product([F(1), F(7, 6), F(3, 2), F(4)], repeat=2):
        transfer(random, source, target)
    print('Nested and crossing probes, 224 cutoff cases and 16 changes of circumference')
