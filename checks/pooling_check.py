"""Finite tests for notes/POOLING.md, using exact arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt

if __package__:
    from .private_bits_check import reduce_rows
    from .releases_check import line_audiences, subsets
else:
    from private_bits_check import reduce_rows
    from releases_check import line_audiences, subsets


def matching(intervals, words):
    """Maximum matching of required first and last incidences, using copies."""
    copies = [(i, b) for i, w in enumerate(words) for b in range(w)]
    adj = {l: [r for r in copies if (l[0], r[0]) in intervals] for l in copies}
    used = {}

    def augment(l, seen):
        for r in adj[l]:
            if r in seen:
                continue
            seen.add(r)
            if r not in used or augment(used[r], seen):
                used[r] = l
                return True
        return False

    for l in copies:
        augment(l, set())
    return [(l[0], r[0]) for r, l in used.items()]


def interval_code(intervals, words):
    """Build a minimum code and check the entire space of learned parities."""
    indices = range(len(words))
    if any({x[j] for x in intervals} != set(indices) for j in (0, 1)):
        return None
    edges = matching(intervals, words)
    expected = 2 * sum(words) - len(edges)
    for side in (0, 1):
        for i in indices:
            missing = words[i] - sum(e[side] == i for e in edges)
            edges.extend([min(e for e in intervals if e[side] == i)] * missing)
    assert len(edges) == expected
    weight = sum(words)
    start = [sum(words[:i]) for i in indices]
    forms = [None] * len(edges)
    free = weight
    for i in indices:
        # Direct deliveries first. Pair only nonsingleton channels.
        single = [a for a, e in enumerate(edges) if e == (i, i)]
        incoming = [a for a, (l, r) in enumerate(edges) if l < r == i]
        outgoing = [a for a, (l, r) in enumerate(edges) if i == l < r]
        assert len(single) <= words[i]
        for b in range(words[i]):
            bit = 1 << (start[i] + b)
            if b < len(single):
                forms[single[b]] = bit
            else:
                forms[outgoing.pop()] = forms[incoming.pop()] ^ bit
        for a in outgoing:
            forms[a] = 1 << free
            free += 1
    assert free == expected
    assert len(reduce_rows(forms)) == free
    for left, right in combinations_with_replacement(indices, 2):
        heard = [f for f, (l, r) in zip(forms, edges, strict=True) if l <= right and left <= r]
        # Random bits have high indices. Eliminating them leaves exactly the
        # input forms constant over each fiber of a contiguous pool's record.
        basis = reduce_rows(heard)
        own = set(range(start[left], start[right] + words[right]))
        assert {j for j in basis if j < weight} == own
        mask = sum(1 << j for j in own)
        assert all((v & mask) == v for j, v in basis.items() if j < weight)
        if weight <= 4:
            records = {}
            for play in range(1 << free):
                record = tuple((play & v).bit_count() % 2 for v in heard)
                records.setdefault(record, set()).add(play % (1 << weight))
            for possible in records.values():
                assert len({v & mask for v in possible}) == 1
                assert len(possible) == 1 << (weight - len(own))
    return expected


def incidence_minimum(intervals, words):
    """Independent exhaustive minimum with one demand per ordered pair."""
    n = len(words)
    # j=n means the empty observer, important when n=1.
    asks = [(i, j) for i in range(n) for j in range(n+1) if i != j]
    masks = [frozenset(k for k, (i, j) in enumerate(asks)
                       if l <= i <= r and not l <= j <= r) for l, r in intervals]
    if set().union(*masks) != set(range(len(asks))):
        return None

    @lru_cache(None)
    def cost(needs):
        if max(needs) == 0:
            return 0
        h = needs.index(max(needs))
        return 1 + min(cost(tuple(v - int(k in mask and v > 0)
                                  for k, v in enumerate(needs)))
                       for mask in masks if h in mask)

    return cost(tuple(words[i] for i, _ in asks))


def abstract_intervals():
    count = ok = 0
    for n in range(1, 5):
        for family in subsets(combinations_with_replacement(range(n), 2)):
            for words in ([(1,)*n, (1, 2, 1, 2)] if n == 4 else product((1, 2), repeat=n)):
                intervals = set(family)
                price = interval_code(intervals, words)
                if n <= 3 or sum(words) == 4:
                    assert price == incidence_minimum(intervals, words)
                pairs = [set(g) for g in subsets(range(n)) if len(g) <= 2]
                assert all(any(l <= i <= r and not any(l <= j <= r for j in g)
                               for l, r in intervals) for g in pairs
                           for i in range(n) if i not in g) == all(
                               (i, i) in intervals for i in range(n))
                count += 1
                ok += price is not None
    print(f'{count} interval families with word lengths, {ok} feasible. All codes exact.')


def schedules(l, r):
    """All nonempty reachable intervals as a line calendar moves forward."""
    if l > r:
        yield []
    else:
        for left, right in [(1, 0), (0, 1), (1, 1)] if l < r else [(1, 0)]:
            for rest in schedules(l+left, r-right):
                yield [frozenset((l, r))] + rest


def credit(endpoints, values, budget):
    """Consecutive selected intervals suffice to calculate the new credit."""
    scores = {0: sum(values[i] for i in endpoints[0])}
    for _ in range(budget-1):
        scores = {j: max(v + sum(values[i] for i in e-endpoints[h])
                         for h, v in scores.items() if h <= j)
                  for j, e in enumerate(endpoints)}
    return max(scores.values())


def line():
    tested, distinct = 0, 0
    for n in range(1, 7):
        # Two different deletions of the final pair can give the same last
        # nonempty interval. Deduplicate the reachable sequences.
        chains = set(map(tuple, schedules(0, n-1)))
        for ends in chains:
            p = 2 * (min(ends[-1]) + max(ends[-1]))
            dates = range(len(ends))
            events = []
            for i in range(n):
                b = 4*i - p
                last = max(j for j, e in enumerate(ends) if min(e) <= i <= max(e))
                events.append((b, last+abs(b)))
            assert all(abs(t-u) < abs(x-y) for (x, t), (y, u) in combinations(events, 2))
            visible = {j: line_audiences(events, j) for j in dates}
            for j in dates:
                l, r = min(ends[j]), max(ends[j])
                assert visible[j] == ({frozenset(range(l, i+1)) for i in range(l, r+1)}
                                      | {frozenset(range(i, r+1)) for i in range(l, r+1)})
                if j:
                    assert visible[j] == line_audiences(events, Q(2*j-1, 2))
            internal = [e for e in ends if len(e) == 2 and e.isdisjoint(ends[0])]
            mu = max(len(s) for s in subsets(internal) if len(set().union(*s)) == 2*len(s))
            distinct += 1
            for words in ((1,)*n, tuple(1+i % 3 for i in range(n))):
                best = {}
                for extra in subsets(dates[1:]):
                    chosen = (0, *extra)
                    possible = set().union(*(visible[j] for j in chosen))
                    paid = set().union(*(ends[j] for j in chosen))
                    assert paid == {i for i in range(n) if frozenset([i]) in possible}
                    intervals = {(min(g), max(g)) for g in possible}
                    score = sum(words[i] for i in paid)
                    assert len(matching(intervals, words)) == score
                    best[len(chosen)] = max(score, best.get(len(chosen), 0))
                    tested += 1
                for d, score in best.items():
                    assert score == credit(ends, words, d)
                    if sum(words) == n:
                        assert score == min(n, d+1+min(d-1, mu))
    print(f'{distinct} reachability sequences, {tested} calendars. Weighted and unit prices agree.')


def windows():
    """Optimize over all real dates via the exact interval for each relay."""
    spaces = [
        [[abs(i-j) for j in range(6)] for i in range(6)],
        [[min(abs(i-j), 7-abs(i-j)) for j in range(7)] for i in range(7)],
        [[0 if i == j else 1 for j in range(5)] for i in range(5)],
    ]
    total = 0
    for d in spaces:
        p = 0
        sites = range(len(d))
        for b, ends in product(sites, combinations(sites, 2)):
            t = d[p][b] + 3
            u = {c: t + d[b][c] - Q(2, 3) for c in ends}

            def bounds(m, target, time, q):
                left = max(u[c]+q-d[p][m]-d[m][c] for c in ends)
                right = time-d[p][m]-d[m][target]
                return left, right  # (left,right] intersected with [0,infinity)

            if any(l < 0 <= h for l, h in (bounds(m, b, t, 0) for m in sites)):
                continue

            def earliest(q):
                return min((max(0, l), m, h)
                           for m in sites for l, h in [bounds(m, b, t, q)]
                           if h >= 0 and l < h)

            for n in (1, 2, 5):
                margin = Q(1, 6*n)
                prev = -1
                chosen = []
                for i in range(n):
                    q = (3*i+1) * margin
                    a = earliest(q)[0]
                    inf, m, high = earliest(q+margin)
                    assert inf >= a+margin and prev < a
                    s = inf + min(high-inf, margin)/2
                    tau = s+d[p][m]
                    assert tau+d[m][b] <= t
                    assert all(tau+d[m][c] > u[c]+q+margin for c in ends)
                    for z in sites:
                        low, high = bounds(z, m, tau, q)
                        if high >= 0 and low < high:
                            assert a <= max(low, 0) <= high <= s
                    chosen.append((s, m, tau, q))
                    prev = s
                # Test the necessity of each distinction on inputs 0 and i+1.
                for i, (_, m, tau, q) in enumerate(chosen):
                    heard = {j for j, (_, z, v, _) in enumerate(chosen) if v+d[z][m] <= tau}
                    pool = {j for j, (_, z, v, _) in enumerate(chosen)
                            if any(v+d[z][c] <= u[c]+q for c in ends)}
                    assert i in heard - pool
                total += 1
    assert total > 0
    print(f'{total} amplifications. All real serving windows disjoint, strict margins retained.')


def size_bound():
    """Use an integer metric with zero and positive detours."""
    count = 0
    for n, h in product(range(1, 9), range(2, 6)):
        sites = range(n)
        for p in sites:
            d = [[min(abs(i-j), n-abs(i-j)) for j in sites] for i in sites]
            # Windows in (0,1), scaled up so all times are integers.
            m = n*(h-1)
            scale = 2*m+1
            steps = [(i, b) for i in range(1, h)
                     for b in sorted(sites, key=lambda x: -d[p][x])]
            send = [(i, b, 2*j+2) for j, (i, b) in enumerate(steps)]
            for i, b, s in send:
                for end in (s-1, s):
                    heard = {j for j, y, u in send
                             if u+scale*(d[p][y]+d[y][b]) <= end+scale*d[p][b]}
                    assert heard == set(range(1, i+int(end == s)))
                # Every date witnessing a new arrival falls in (s-1,s].
                for y in sites:
                    latest = s+scale*(d[p][b]-d[p][y]-d[y][b])
                    assert latest == s or latest < 0
            count += 1
    print(f'{count} finite metrics with input sizes. Each refinement forces a separate date.')


def star():
    """Grow a rational metric one point at a time and test all old distances."""
    total = 0
    for k in range(1, 5):
        ends = range(1, k+2)
        p = 1
        d = [[Q(0 if i == j else 2 if 0 in (i, j) else 4)
              for j in range(k+2)] for i in range(k+2)]

        def overlap(a, h):
            return (d[0][a]+2-d[a][h])/2

        for x in range(k+4):
            rho = d[0][x]
            for theta in [Q(1, 4), Q(3, 4), Q(1)]:
                for h in ends if rho + theta < 1 else [None]:
                    r = 1-rho if h == p else theta
                    w = r-theta if h == p else theta
                    sites = range(len(d))
                    dist = [r+d[x][a] for a in sites]
                    if h is not None:
                        extra = r+d[x][h]-2*w
                        dist = [min(v, extra+d[h][a]) for a, v in enumerate(dist)]
                    assert dist[x] == r and dist[p]+r == d[p][x]+2*theta
                    for a in sites:
                        assert sum(overlap(a, g) > 1 for g in ends) <= 1
                        if h is None or overlap(a, h) <= 1:
                            assert dist[a] == r+d[x][a]
                    assert min(dist) > 0
                    assert all(abs(dist[a]-dist[b]) <= d[a][b] <= dist[a]+dist[b]
                               for a, b in combinations(sites, 2))
                    for row, v in zip(d, dist, strict=True):
                        row.append(v)
                    y = len(d)
                    d.append(dist+[Q(0)])
                    assert sum(overlap(y, g) for g in ends) <= 2
                    if dist[0] < 1:
                        assert overlap(y, p) == 0
                        assert sum(overlap(y, g) for g in ends) == dist[0]
                    total += 1
        assert all(2*row[0] > 1 or min(row[0]+row[c] for c in ends if c != p)
                   <= 3-Q(1, k) for row in d)
    print(f'{total} star additions. Triangle inequalities, old distances and source gap passed.')


def plane():
    # Enclose all the radicals by exact rational endpoints. For a channel
    # missing both ends, the estimate after squaring is r < eps*D/(D-y-eps).
    precision = 10**10
    for n in range(1, 65):
        eps = Q(1, 16*n)
        previous = Q(4)
        for i in range(1, n+1):
            y = Q(i, n)
            value = 1+y*y
            lo = Q(isqrt(int(value * precision**2)), precision)
            hi = lo + Q(1, precision)
            assert lo**2 <= value < hi**2
            assert lo-y-eps > 0 and hi/(lo-y-eps) < 5
            first, last = 3-hi+eps-y, 3-lo+eps-y
            assert first > 0 and first+y+lo > 3
            assert last < previous
            previous = first - 11*eps
    print('Plane, 1 through 64 recipients. Positive slack and disjoint bounds certified.')


if __name__ == '__main__':
    windows()
    size_bound()
    star()
    plane()
    abstract_intervals()
    line()
