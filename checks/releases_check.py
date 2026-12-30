"""Finite release-date checks. See notes/RELEASES.md.

Compare scheduling via the last possible dates with exhaustive date subsets
using the full (uncompressed) channel criteria. All arithmetic is exact.
"""
from fractions import Fraction as Q
from itertools import chain, combinations, product

if __package__:
    from .disclosure_check import common, partition, pooled
else:
    from disclosure_check import common, partition, pooled


def subsets(values):
    values = tuple(values)
    return chain.from_iterable(combinations(values, k) for k in range(len(values) + 1))


def line_audiences(events, s):
    """Test all endpoints and open cells at a release, retaining nonempty audiences."""
    ends = {Q(0)}
    for b, t in events:
        if abs(b) <= t - s:
            ends.update((Q(b-t+s, 2), Q(b+t-s, 2)))
    cuts = sorted(ends)
    sites = ends | {(a + b) / 2 for a, b in zip(cuts, cuts[1:])}
    return frozenset(frozenset(i for i, (b, t) in enumerate(events)
                               if s + abs(x) + abs(x-b) <= t) for x in sites) - {frozenset()}


def refines(part, other):
    return all(a != b or u == v for (a, u), (b, v) in
               combinations(zip(part, other, strict=True), 2))


def test_line(events, targets, mode):
    """Compare the global channel criterion with local monotone witnesses."""
    indices = range(len(events))
    size = len(targets[0])
    trivial = (0,) * size
    pools = [()] + [(i,) for i in indices]
    if mode == 'all':
        pools = list(subsets(indices))
    elif mode == 'specified':
        pools.append((0, 2))
    relations = [pooled([targets[j] for j in g], size) for g in pools]
    last = [t-abs(b) for b, t in events]
    ends = sorted({0} | {x for x in last if x >= 0})
    # The left endpoints have equal slopes, and so do the right endpoints.
    # Every nonempty interval contains zero. Only reachability can change.
    dates = sorted(set(ends) | {Q(a + b, 2) for a, b in zip(ends, ends[1:])})
    aud = {s: line_audiences(events, s) for s in dates}
    joins = {c: common([targets[i] for i in c], size)
             for c in frozenset().union(*aud.values())}

    def success(channels):
        if mode == 'deterministic':
            return all(pooled([joins[c] for c in channels if i in c], size) == targets[i]
                       for i in indices)
        views = [{c for c in channels if not c.isdisjoint(g)} for g in pools]
        return all(not views[i] <= views[j] or refines(relations[j], relations[i])
                   for i, j in product(range(len(pools)), repeat=2))

    optimum = next((len(d) for d in subsets(dates)
                    if success(set().union(*(aud[s] for s in d)))), None)
    causal = all(last[i] >= 0 or part == trivial for i, part in enumerate(targets))
    causal &= all(t + abs(b-y) > u or refines(targets[j], targets[i])
                  for i, (b, t) in enumerate(events) for j, (y, u) in enumerate(events))
    assert causal == (optimum is not None)
    if not causal:
        return False

    def serves(i, s):
        channels = [c for c in aud[s] if i in c]
        pairs = [(x, y) for x, y in combinations(range(size), 2)
                 if targets[i][x] != targets[i][y]]
        if mode == 'deterministic':
            return all(any(joins[c][x] != joins[c][y] for c in channels) for x, y in pairs)
        if mode == 'all':
            # Use one maximal excluded pool per pair instead of the full list.
            excluded = [{j for j in indices if targets[j][x] == targets[j][y]}
                        for x, y in pairs]
        else:
            excluded = [g for g, e in zip(pools, relations, strict=True)
                        if not refines(e, targets[i])]
        return all(any(c.isdisjoint(g) for c in channels) for g in excluded)

    pending = {i for i in indices if targets[i] != trivial}
    windows = {i: {s for s in dates if serves(i, s)} for i in pending}
    for i in pending:
        assert windows[i] == {s for s in dates if min(windows[i]) <= s <= last[i]}
    selected = []
    while pending:
        s = min(last[i] for i in pending)
        selected.append(s)
        pending = {i for i in pending if s not in windows[i]}
    assert len(selected) == optimum and success(set().union(*(aud[s] for s in selected)))
    return True


def schedules():
    cases = [
        [(-3, 5), (1, 5), (3, 5)],
        [(1, 5), (2, 5), (3, 5)],
        [(1, 1), (-1, 2), (0, 4)],
        [(-1, 2), (-1, 2), (3, 2)],
        [(0, 2), (1, 4), (2, 4)],
        [(0, 0), (0, 2), (0, 5)],
    ]
    labels = sorted({partition(v) for v in product(range(3), repeat=3)})
    assert len(labels) == 5
    count = feasible = 0
    for events in cases:
        for targets in product(labels, repeat=3):
            for mode in ('deterministic', 'individual', 'specified', 'all'):
                feasible += test_line(events, targets, mode)
                count += 1
    print(f'{count} instances on the line, {feasible} feasible. All last-date minima agree.')


def min_cover(ground, sets):
    return min(len(c) for c in subsets(sets) if set().union(*c) == ground)


def finite_metrics():
    """Test all covers by distinct nonempty subsets of three points."""
    ground = {0, 1, 2}
    n = len(ground)
    total = 0
    for sets in subsets([frozenset(s) for s in subsets(ground) if s]):
        if set().union(*sets) != ground:
            continue
        k = len(sets)
        # Integer units of delta. The first n points are q_i, then the k
        # auxiliary m_j, then the source and the one ignorant reader.
        unit = 4*(n+k+1)
        p, f = n+k, n+k+1
        points = range(f+1)
        dist = [[0 if i == j else 2*unit for j in points] for i in points]
        dist[p][f] = dist[f][p] = unit
        for i in ground:
            dist[p][i] = dist[i][p] = 2*unit - 2*(i+1)
            dist[f][i] = dist[i][f] = unit
        for j, members in enumerate(sets):
            m = n+j
            dist[p][m] = dist[m][p] = 2*unit - 2*(j+1)
            for i in ground:
                dist[m][i] = dist[i][m] = unit + (i not in members)
        assert all(dist[i][j] <= dist[i][a]+dist[a][j] for i, a, j in product(points, repeat=3))
        # Every threshold is integral, so rounding a date up preserves all receipts.
        served = {}
        for s in range(4*unit + 1):
            group = set()
            for m in points:
                if s+dist[p][m]+dist[m][f] > 5*unit-1:
                    group.update(i for i in ground if s+dist[p][m]+dist[m][i] <= 4*unit)
            if group:
                served[s] = group
        expect = {unit + 2*(j+1): members for j, members in enumerate(sets)}
        expect.update({2*unit + 2*(i+1): {i} for i in ground})
        assert served == expect
        assert min_cover(ground, served.values()) == min_cover(ground, sets)
        total += 1
    assert total == 109
    print(f'All {total} covers. Metric inequalities, actual audiences, exact minimum dates.')


def gap():
    # The two-point missing-midpoint instance. The source and the reader
    # required to remain ignorant share a site but have different data.
    def served(s):
        return {x for m in [0, 2] if s+2*m > 3
                for x in [0, 2] if s+m+abs(m-x) <= 4}
    assert served(0) == {0, 2} and served(2) == {2} and served(4) == {0}
    # At 0, looking away from -1 in the three-point metric, D increases.
    def excess(t):
        return max(abs(m)+abs(m+1) for m in [-1, 0, 1] if 2*abs(m) <= t) - t
    assert excess(1) == 0 and excess(2) == 1
    print('Two finite counterexamples to the unqualified scheduling rule.')


if __name__ == '__main__':
    schedules()
    finite_metrics()
    gap()
