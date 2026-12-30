"""Finite certificates for FIXED-LABS.md. No numerical spacetime simulation."""
from itertools import combinations, product


def closure(n, edges):
    above = [set() for _ in range(n)]
    for i, j in edges:
        assert i < j  # label by a linear extension
        above[i].add(j)
    for i in reversed(range(n)):
        for j in tuple(above[i]):
            above[i].update(above[j])
    return {(i, j) for i in range(n) for j in above[i]}


def partitions(n, order, sites=()):
    """All partitions of a labelled order into chains, once each."""
    i = len(sites)
    if i == n:
        yield sites
        return
    for x in range(max(sites, default=-1)+2):
        if all((j, i) in order for j in range(i) if sites[j] == x):
            yield from partitions(n, order, sites + (x,))


def verify(sites, order, time):
    """Test path coverage and the three cases of the barrier construction.

    Use integer time in units of 1/16. At the first and last unit of
    travel both constants used in the spatial blend must be on the
    correct side. All convex blends then work, including smooth ones.
    """
    n = len(sites)
    times = [16*(t+1) for t in time]
    limit = max(times) + 16
    labs = [tuple(i for i in range(n) if sites[i] == lab) for lab in set(sites)]
    assert all(times[i] < times[j] for i, j in order)
    vertical = {(i, j) for lab in labs for i, j in combinations(lab, 2)}
    paths = {(i, j) for i, j in order - vertical
             if not any((i, k) in order and (k, j) in order for k in range(i+1, j))}
    assert closure(n, paths | vertical) == order
    for a in range(n):
        upper = {a} | {j for i, j in order if i == a}
        values = [None]*n
        for lab in labs:
            last = max((times[i] for i in lab if i not in upper), default=0)
            first = min((times[i] for i in lab if i in upper), default=limit)
            for i in lab:
                values[i] = (first + last)//2
                assert (times[i] > values[i]) == (i in upper)
                assert times[i] != values[i]
        for i, j in paths:
            assert i not in upper or j in upper
            if j not in upper:
                middle = (times[j] + limit)//2
            elif i in upper:
                middle = times[i]//2
            else:
                middle = (times[i] + times[j])//2
            for vertex in [i, j]:
                for v in [values[vertex], middle]:
                    assert v < times[vertex]-1 if vertex in upper else v > times[vertex]+1
            assert (times[i]+1 < middle < times[j]-1) == (i not in upper and j in upper)


def exhaustive():
    orders = histories = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            order = {e for j, e in enumerate(pairs) if mask >> j & 1}
            if order != closure(n, order):
                continue
            orders += 1
            ranks = []
            for i in range(n):
                ranks.append(max((ranks[j]+1 for j in range(i) if (j, i) in order), default=0))
            for sites in partitions(n, order):
                verify(sites, order, list(range(n)))
                verify(sites, order, ranks)
                histories += 1
    print(f"{orders} orders labelled along a linear extension through size 5, "
          f"{histories} chain partitions, two timings each")


def cycle():
    # The directed three-cycle and all other directed graphs on three
    # labels as two simultaneous layers. The diagonals are vertical.
    optional = [(i, 3+j) for i, j in product(range(3), repeat=2) if i != j]
    for mask in range(1 << len(optional)):
        order = {(i, i+3) for i in range(3)}
        order.update(e for j, e in enumerate(optional) if mask >> j & 1)
        verify((0, 1, 2)*2, order, [0]*3 + [1]*3)
    print("All 64 directed three-site tests with one common start and one common deadline")


def eight_operations():
    # Event labels are consecutive for the computation. The actual times
    # leave a gap between rounds. X, Y on the two registers are separators.
    wx, wy, Y, X, ry, rx, wy2, wx2, X2, Y2, rx2, ry2 = range(12)
    sites = "AAYXBBAAXYBB"
    edges = {(i, j) for i, j in combinations(range(12), 2) if sites[i] == sites[j]}
    order = closure(12, edges | {(wy, Y), (Y, ry), (wx2, X2), (X2, rx2)})
    verify(sites, order, [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15])
    writes = {"x": [wx, wx2], "y": [wy, wy2]}
    separators = {"x": [X, X2], "y": [Y, Y2]}
    # A separating mark strictly between landing and view certifies
    # either visibility (two reaches) or absence (two misses).
    result = []
    for read, bit in [(ry, "y"), (rx, "x"), (rx2, "x"), (ry2, "y")]:
        visible = []
        for w in writes[bit]:
            signs = {((w, m) in order, (m, read) in order) for m in separators[bit]}
            yes, no = (True, True) in signs, (False, False) in signs
            assert yes != no
            visible.append(yes)
        assert visible == sorted(visible, reverse=True)  # same writer, hence FIFO
        result.append(sum(visible))
    assert result == [1, 0, 2, 1]
    print("Fixed-lab read values for the eight operations:", result)


def audiences(rows, m):
    n = len(rows)
    early, late, reader = [list(range(a, a+b)) for a, b in [(1, m), (1+m, m), (1+2*m, n)]]
    sites = [0] + early*2 + reader
    edges = set(zip(early, late)) | {(0, i) for i in late+reader}
    edges.update((late[j], reader[i]) for i, row in enumerate(rows) for j in row)
    order = closure(len(sites), edges)
    verify(sites, order, [0] + [1]*m + [2]*m + [3]*n)
    for j in range(m):
        assert (0, early[j]) not in order and (0, late[j]) in order
        for i, row in enumerate(rows):
            assert ((early[j], reader[i]) in order) == (j in row)
            assert ((late[j], reader[i]) in order) == (j in row)


def six_readers():
    for mask in range(512):
        rows = [{j for j in range(3) if mask >> (3*i+j) & 1} for i in range(3)]
        audiences(rows, 3)
    pairs = list(combinations(range(4), 2))
    audiences(pairs, 4)
    possible = [{} for _ in pairs]
    for bits, coins in product(range(64), repeat=2):
        words = [0]*4
        for i, (j, k) in enumerate(pairs):
            words[j] |= coins & (1 << i)
            words[k] |= (bits ^ coins) & (1 << i)
        for i, (j, k) in enumerate(pairs):
            possible[i].setdefault((words[j], words[k]), set()).add(bits)
    for i, records in enumerate(possible):
        for (a, b), inputs in records.items():
            assert inputs == {x for x in range(64) if ((x ^ a ^ b) & (1 << i)) == 0}
    print("All 512 three-by-three tables and all 4096 plays of the six-reader example")


if __name__ == "__main__":
    exhaustive()
    cycle()
    eight_operations()
    six_readers()
