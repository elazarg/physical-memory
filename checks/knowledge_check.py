"""Place fresh registers on a line for prescribed information partitions.

Run .venv/bin/python -B checks/knowledge_check.py for the examples and tests.
Use synthesize(sends, cuts, rows, goals, base) on a finite input table.
Positions and times should be integers or fractions. All parts stay at rest.
"""
from fractions import Fraction
from itertools import combinations, product
from random import Random

import z3


def interval(send, cut):
    """Closed set of register positions seen at this checkpoint, or None."""
    a, s = send
    b, t = cut
    d = t - s
    if abs(a - b) > d:
        return None
    return Fraction(a + b - d, 2), Fraction(a + b + d, 2)


def arrives(send, cut, m):
    a, s = send
    b, t = cut
    return s + abs(a - m) + abs(m - b) <= t


def candidates(send, cuts, forbidden):
    """Two safe placements. Every safe audience is included in one of theirs."""
    intervals = [interval(send, cut) for cut in cuts]
    avoid = [intervals[i] for i in forbidden if intervals[i] is not None]
    if not avoid:
        return send[0], send[0]
    left = min(a for a, _ in avoid)
    right = max(b for _, b in avoid)
    # All nonempty intervals contain the source. Just outside either end
    # of the forbidden union, keep every reachable reader on that side.
    edges = [ab for ab in intervals if ab is not None]
    lo = max((a for a, _ in edges if a < left), default=left - 2)
    hi = min((b for _, b in edges if b > right), default=right + 2)
    return (lo + left) / 2, (hi + right) / 2


def realizes(sends, cuts, rows, goals, base, places):
    """Check the original definition, without the SAT reduction."""
    for cut, goal, given in zip(cuts, goals, base, strict=True):
        seen = [j for j, (w, m) in enumerate(zip(sends, places, strict=True))
                if arrives(w, cut, m)]
        views = [(given[h], *(row[j] for j in seen)) for h, row in enumerate(rows)]
        for h, k in combinations(range(len(rows)), 2):
            if (goal[h] == goal[k]) != (views[h] == views[k]):
                return False
    return True


def synthesize(sends, cuts, rows, goals, base=None):
    """Return a placement serving all rows, or None if impossible.

    sends[j] and cuts[i] are (position, time). rows[h][j] is the value
    sent in history h. goals[i][h] labels the desired information class
    at checkpoint i. base labels what is already known there, including
    private memory. Only equality between labels at the same cut matters.
    """
    n, k, u = len(rows), len(sends), len(cuts)
    if base is None:
        base = [[0]*n for _ in cuts]
    if (not n or any(len(row) != k for row in rows) or
            any(len(x) != u or any(len(col) != n for col in x) for x in (goals, base))):
        raise ValueError('Inconsistent table dimensions or no histories')
    if any(not isinstance(v, (int, Fraction)) for point in (*sends, *cuts) for v in point):
        raise ValueError('Use integers or fractions for positions and times')
    forbidden = [set() for _ in sends]
    distinguish = []
    for h, g in combinations(range(n), 2):
        diff = [j for j in range(k) if rows[h][j] != rows[g][j]]
        for i in range(u):
            if goals[i][h] == goals[i][g]:
                if base[i][h] != base[i][g]:
                    return None
                for j in diff:
                    forbidden[j].add(i)
            elif base[i][h] == base[i][g]:
                distinguish.append((i, diff))
    sites = [candidates(w, cuts, blocked) for w, blocked in zip(sends, forbidden)]
    right = [z3.Bool(f'right_{j}') for j in range(k)]
    solver = z3.Solver()
    for i, diff in distinguish:
        clause = []
        for j in diff:
            l, r = (arrives(sends[j], cuts[i], m) for m in sites[j])
            if l and r:
                break
            if l or r:
                clause.append(right[j] if r else z3.Not(right[j]))
        else:
            if not clause:
                return None
            solver.add(z3.Or(clause))
    result = solver.check()
    if result == z3.unsat:
        return None
    assert result == z3.sat
    model = solver.model()
    places = [site[z3.is_true(model.eval(v, model_completion=True))]
              for v, site in zip(right, sites)]
    assert realizes(sends, cuts, rows, goals, base, places)
    return places


def representatives(send, cuts):
    """All audiences by a direct sweep of endpoints, open gaps and tails."""
    bounds = sorted({x for cut in cuts for x in (interval(send, cut) or ())})
    if not bounds:
        return [0]
    points = bounds + [bounds[0] - 1, bounds[-1] + 1]
    points.extend((x+y)/2 for x, y in zip(bounds, bounds[1:]))
    return list({tuple(arrives(send, cut, m) for cut in cuts): m for m in points}.values())


def examples():
    # The x,y placements in KNOWLEDGE. Only the admissible histories change.
    sends = [(0, 0), (0, 4)]
    cuts = [(1, 12), (1, 18)]
    places = [-8, -2]
    assert [[s + abs(a-m) + abs(m-b) for b in (0, 1)] for (a,s),m in zip(sends,places)] == [
        [16, 17], [8, 9]]
    for rows in [list(product((0, 1), repeat=2)), [(0,0), (1,1)]]:
        base = [[0]*len(rows)]*2
        goals = [[y for x, y in rows], rows]
        assert realizes(sends, cuts, rows, goals, base, places)
        assert synthesize(sends, cuts, rows, goals, base) is not None
        assert realizes(sends, cuts, rows, [rows, rows], base, places) == (len(rows) == 2)
    # Placement can neither erase prior knowledge nor require a new
    # register for a distinction the observer already makes.
    assert synthesize([(0,0)], [(1,2)], [[0],[1]], [[0,0]], [[0,1]]) is None
    assert synthesize([], [(1,2)], [[],[]], [[0,1]], [[0,1]]) == []
    # No placement can satisfy all four. Removing any one constraint works.
    cuts = [(8,12), (-8,12), (-3,5), (3,5)]
    goals = [[0,1], [0,1], [0,0], [0,0]]
    assert [interval((0,0), cut) for cut in cuts] == [(-2,10), (-10,2), (-4,1), (-1,4)]
    assert synthesize([(0,0)], cuts, [[0],[1]], goals) is None
    for i in range(4):
        assert synthesize([(0,0)], cuts[:i]+cuts[i+1:], [[0],[1]], goals[:i]+goals[i+1:]) is not None
    print('Fixed apparatus with free or copied choices and sharp four-checkpoint obstruction passed.')


def hypergraphs():
    # A public edge label and the bit z on the vertices of that edge.
    # Seven triples of the Fano plane, and all their nonempty subsets.
    triples = [frozenset((i, (i+1)%7, (i+3)%7)) for i in range(7)]
    cuts = [(-3,5), (1,5), (3,5)]
    count = 0
    for mask in range(1, 1 << 7):
        edges = [e for i, e in enumerate(triples) if mask >> i & 1]
        good = any(all(len({color[v] for v in e}) == 2 for e in edges)
                   for color in product(range(2), repeat=7))
        plays = list(product(range(len(edges)), range(2)))
        rows = [[z * (v in edges[e]) for v in range(7)] + [(e >> j) & 1 for j in range(3)]
                for e,z in plays]
        goals = [plays, [e for e,z in plays], plays]
        # One writer using strictly ordered appointments in a short window.
        sends = [(0, Fraction(i, 100)) for i in range(10)]
        assert (synthesize(sends, cuts, rows, goals) is not None) == good == (mask < 127)
        count += 1
    print(f'Checked {count} hypergraphs against all two-colourings. The Fano plane is infeasible.')


def cross_check():
    rng = Random(12)
    feasible = 0
    for trial in range(400):
        n, k, u = rng.randint(2,6), rng.randint(1,3), rng.randint(1,5)
        sends = [(rng.randint(-2,2), rng.randint(0,2)) for _ in range(k)]
        cuts = [(rng.randint(-4,4), rng.randint(0,9)) for _ in range(u)]
        rows = [[rng.randrange(2) for _ in sends] for _ in range(n)]
        base = [[rng.randrange(rng.choice((1,1,2))) for _ in rows] for _ in cuts]
        options = [representatives(w, cuts) for w in sends]
        if trial % 2:
            places = [rng.choice(ms) for ms in options]
            goals = [[(given[h], *(row[j] for j, w in enumerate(sends) if arrives(w, cut, places[j])))
                      for h, row in enumerate(rows)] for cut, given in zip(cuts, base)]
        else:
            goals = [[rng.randrange(3) for _ in rows] for _ in cuts]
        direct = any(realizes(sends, cuts, rows, goals, base, ms) for ms in product(*options))
        assert (synthesize(sends, cuts, rows, goals, base) is not None) == direct
        feasible += direct
    print(f'400 small instances matched exhaustive interval search ({feasible} feasible).')


if __name__ == '__main__':
    examples()
    hypergraphs()
    cross_check()
