"""Finite steps in ONEPOINT and SURFACES. No discretization of the continuum proofs."""
from collections import defaultdict
from itertools import combinations, permutations, product

from ladder_check import simulate, simulate_intervals
from universal_check import orders


def margin(n, a, b):
    return (n + 1) * (b.bit_count() - a.bit_count()) - n * (a ^ b).bit_count()


def inclusion():
    for n in range(1, 9):
        for a, b in permutations(range(1 << n), 2):
            gap = margin(n, a, b)
            assert abs(gap) >= 1 and (gap > 0) == (a & b == a)

    count = 0
    for n in range(1, 7):
        for past in orders(n):
            labels = [mask | (1 << i) for i, mask in enumerate(past)]
            for i, j in permutations(range(n), 2):
                assert (margin(n, labels[i], labels[j]) > 0) == bool(past[j] & (1 << i))
            count += 1
    assert count == 5231
    print(f'All directed subset pairs through 8 bits and {count} orders through 6 events')


def stationary():
    """Distance coordinates, then replay allowing errors of 1/5 in each mark."""
    # Two threads and two registers at four sites. Includes pending own writes.
    events = [(0, 'W', 0), (1, 'W', 0), (0, 'R', 0), (1, 'W', 1), (0, 'R', 1)]
    times = [0, 1, 4, 3, 6]
    k = len(events)
    count = 0
    outcomes = set()
    for entries in product(range(1, 4), repeat=6):
        d = [[0]*4 for _ in range(4)]
        for (i, j), length in zip(combinations(range(4), 2), entries):
            d[i][j] = d[j][i] = length
        if any(d[i][j] > d[i][h] + d[h][j] for i, j, h in permutations(range(4), 3)):
            continue
        grid = [row + [0]*(2*k-4) for row in d]
        for i, j in combinations(range(4), 2):
            assert max(abs(x-y) for x, y in zip(grid[i], grid[j])) == d[i][j]

        marks = [t + (1 if op == 'W' else -1)*d[p][2+reg]
                 for t, (p, op, reg) in zip(times, events)]
        if len({(reg, mark) for (_, _, reg), mark in zip(events, marks)}) != k:
            continue  # Only strict schedules are inputs to the approximation step.
        expected = simulate(events, times, marks)
        actual = simulate_intervals(events, [5*t for t in times],
                                    [(5*x-1, 5*x+1) for x in marks])
        assert actual == expected
        rf, mo = actual
        outcomes.add((rf[2], rf[4], mo[0]))
        count += 1
    assert {r for r, _, _ in outcomes} == {0, 1}
    assert {r for _, r, _ in outcomes} == {None, 3}
    assert len({order for _, _, order in outcomes}) == 2
    print(f'{count} strict stationary schedules with {len(outcomes)} source and landing orders')


def quotient(twist):
    """Triangulate a square grid with opposite sides identified, one optionally reversed."""
    n = 4

    def vertex(i, j):
        return (j % n)*n + ((-i if twist and j == n else i) % n)

    for i, j in product(range(n), repeat=2):
        a, b, c, d = (vertex(i+x, j+y) for x, y in [(0, 0), (1, 0), (1, 1), (0, 1)])
        yield a, b, c
        yield a, c, d


def orientable(triangles, edges):
    """Each flag is ordered vertex, edge, face. Neighbors must have opposite signs."""
    incidence = defaultdict(list)
    for t in triangles:
        for edge in combinations(t, 2):
            incidence[edge].append(t)
    assert set(incidence) == set(edges)
    dual = defaultdict(list)
    for a, b in incidence.values():  # Each edge must have exactly two triangles.
        dual[a].append(b)
        dual[b].append(a)
    root = next(iter(triangles))
    signs = {root: 1}
    todo = [root]
    while todo:
        a = todo.pop()
        for b in dual[a]:
            if b not in signs:
                signs[b] = -signs[a]
                todo.append(b)
    assert len(signs) == len(triangles)
    return all(signs[a] != signs[b] for a, b in incidence.values())


def subdivision(faces, chi, oriented):
    """Return the graph of chains and check that all triangles are exactly the flags."""
    cells = {frozenset(c) for f in faces for r in (1, 2, 3) for c in combinations(f, r)}
    assert sum((-1)**(len(c)-1) for c in cells) == chi
    labels = sorted(cells, key=lambda c: (len(c), sorted(c)))
    n = len(labels)
    links = [set() for _ in labels]
    edges = []
    for i, j in combinations(range(n), 2):
        if labels[i] < labels[j]:
            edges.append((i, j))
            links[i].add(j)
            links[j].add(i)
    assert min(map(len, links)) >= 3
    triangles = {(i, j, k) for i, j in edges for k in links[i] & links[j] if j < k}
    index = {c: i for i, c in enumerate(labels)}
    flags = {tuple(index[frozenset(p[:r])] for r in (1, 2, 3))
             for face in faces for p in permutations(face)}
    assert triangles == flags and len(flags) == 6*len(faces)
    assert orientable(triangles, edges) == oriented
    assert n - len(edges) + len(triangles) == chi
    return n, edges


def replay(n, edges):
    """Equilateral triangles of side 8*n. Allow all distances within the proved bounds."""
    # For a requested bit the reader sits at its site or an incident edge midpoint.
    # Any other vertex is at least one altitude away, even with paths across faces.
    # A simple edge path from a nearest endpoint gives the upper bound 8*n*n.
    assert (6*n)**2 < (8*n)**2 - (4*n)**2
    writes = [(i, 'W', i) for i in range(n)]
    order = {i: (i,) for i in range(n)}
    requests = [(i,) for i in range(n)] + edges
    count = n
    # Readers have no writes and cannot affect each other. Replay each against
    # the same writes to avoid comparing every pair of reads in the simulator.
    for reader, request in enumerate(requests, n):
        events = writes.copy()
        issue = [0]*n
        bounds = [(0, 0)]*n
        expected = {}
        offset = 4*n if len(request) == 2 else 0
        for step, bit in enumerate(sorted(range(n), key=lambda i: i not in request), 1):
            hit = bit in request
            expected[len(events)] = bit if hit else None
            events.append((reader, 'R', bit))
            t = offset + step
            issue.append(t)
            low, high = (0, offset) if hit else (6*n, 8*n*n)
            bounds.append((t-high, t-low))
        assert simulate_intervals(events, issue, bounds) == (expected, order)
        count += len(expected)
    assert count == n + n*(n+len(edges))
    return count


if __name__ == '__main__':
    inclusion()
    stationary()
    surfaces = [('sphere', list(combinations(range(4), 3)), 2, True),
                ('torus', list(quotient(False)), 0, True),
                ('Klein bottle', list(quotient(True)), 0, False)]
    for name, faces, chi, oriented in surfaces:
        n, edges = subdivision(faces, chi, oriented)
        operations = replay(n, edges)
        print(f'{name}: {n} sites, {len(edges)} edges, {operations} operations on the surface')
