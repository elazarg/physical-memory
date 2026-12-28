"""Exact tests for shared registers. No new address is allocated for a repeated edge."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from ladder_check import simulate


def square(i, j, x, y):
    # From i to x to j to y to i. Thread labels are numbers, locations are strings.
    return [i, x, j, y]


def realize(walk, role, shift, *, small_gaps=False):
    """Return an actual history witnessing the negative closed walk, or None."""
    edges = list(zip(walk, walk[1:] + walk[:1]))
    cells = [(a, b) if isinstance(a, int) else (b, a) for a, b in edges]
    delta = [shift[c] if isinstance(a, int) else -shift[c] for (a, _), c in zip(edges, cells)]
    if sum(delta) >= 0:
        return None
    n = len(edges)
    ev = [(i, role[i, x], x) for i, x in cells]
    # Each transition through a location compares two effective points.
    # For two reads insert a marker write strictly between them.
    markers = {}
    for e in range(0, n, 2):
        if ev[e][1] == ev[e+1][1] == 'R':
            x = ev[e][2]
            writer = next(i for i, y in role if x == y and role[i, y] == 'W')
            markers[e] = len(ev)
            ev.append((writer, 'W', x))
    # A distinct small perturbation for each operation avoids incidental ties.
    gap = F(-sum(delta), n)
    if small_gaps:
        gap = min(gap, F(1, 8*n))
    times = []
    now = F(0)
    for e, d in enumerate(delta):
        times.append(now if e % 2 == 0 else now + d)
        now += d + gap
    # Any leftover slack belongs to the final thread join.
    assert now == 0 or (small_gaps and now < 0)
    for e in markers:
        i, _, x = ev[markers[e]]
        times.append(times[e] + delta[e] + gap/2 - shift[i, x])
    eps = gap / (8 * len(ev))
    while True:
        t = [s + e*eps for e, s in enumerate(times)]
        m = [s + shift[i, x] for (i, _, x), s in zip(ev, t)]
        if len(set(t)) == len(t) and len(set(m)) == len(m):
            break
        eps /= 2
    assert all(t[e+1] < t[(e+2) % n] for e in range(0, n, 2))
    rf, mo = simulate(ev, t, m)
    # Decode the required inequalities using just the returned versions and mo.
    def rank(e):
        _, k, x = ev[e]
        w = e if k == 'W' else rf[e]
        return -1 if w is None else mo[x].index(w)
    for e in range(0, n, 2):
        if e in markers:
            assert rank(e) < rank(markers[e]) <= rank(e+1)
        elif ev[e+1][1] == 'R':
            assert rank(e) <= rank(e+1)
        else:
            assert rank(e) < rank(e+1)
    return ev, t, rf, mo


def observe_all(result, role, shift):
    """Insert reads of every version wherever the chosen roles permit it."""
    ev, t, rf, mo = result
    ev, t = ev[:], t[:]
    def effective(e):
        i, _, x = ev[e]
        return t[e] + shift[i, x]
    observed = {}
    used = set(t)
    for x, writes in mo.items():
        reader = next((i for i, y in role if x == y and role[i, y] == 'R'), None)
        if reader is None:
            return False
        observed[x] = []
        for k, w in enumerate(writes):
            lo = effective(w)
            hi = effective(writes[k+1]) if k+1 < len(writes) else lo+1
            while True:
                hi = (lo+hi)/2
                issue = hi - shift[reader, x]
                if issue not in used:
                    break
            used.add(issue)
            observed[x].append(len(t))
            t.append(issue)
            ev.append((reader, 'R', x))
    new, order = simulate(ev, t, [effective(e) for e in range(len(ev))])
    assert order == mo and all(new[r] == w for r, w in rf.items())
    assert all(tuple(new[r] for r in sorted(reads, key=t.__getitem__)) == mo[x]
               for x, reads in observed.items())
    return True


def comparisons():
    counts = [0, 0, 0]
    markers = recovered = 0
    for nt, locs in [(2, 'xyz'), (3, 'xy')]:
        cells = list(product(range(nt), locs))
        cycles = [square(i, j, x, y) for i, j in combinations(range(nt), 2)
                  for x, y in combinations(locs, 2)]
        for labels in product('WR', repeat=len(cells)):
            role = dict(zip(cells, labels))
            if any(all(role[i, x] == 'R' for i in range(nt)) for x in locs):
                continue
            # Two different integer tables, including a highly tied symmetric one.
            for uniform in (True, False):
                shift = {c: (1 if uniform else 1 + (7*k + (2 if role[c] == 'W' else 5)) % 11)
                         * (1 if role[c] == 'W' else -1) for k, c in enumerate(cells)}
                def value(loop):
                    i, x, j, y = loop
                    return shift[i, x] - shift[j, x] - shift[i, y] + shift[j, y]
                for a, b in combinations(cycles, 2):
                    if a[0] not in b:
                        a = a[2:] + a[:2]
                    if b[0] != a[0]:
                        b = b[2:] + b[:2]
                    assert a[0] == b[0]
                    for p, q in product((1, 2, 3), repeat=2):
                        weight = p*value(a) - q*value(b)
                        walk = a*p + [b[0], *b[:0:-1]]*q
                        result = realize(walk, role, shift)
                        assert (result is not None) == (weight < 0)
                        if result:
                            markers += len(result[0]) - len(walk)
                            recovered += observe_all(result, role, shift)
                        counts[(weight > 0) - (weight < 0) + 1] += 1
    print('Repeated squares by negative, zero, positive weight', counts,
          'marker writes', markers, 'read-only observations of landing order', recovered)


def detours(sparse=False):
    """Only the earlier writer in each x pair reads the later tag."""
    r, s = square(0, 1, 'x', 'y'), square(0, 1, 'z', 'y')
    def reverse(walk):
        return [walk[0], *walk[:0:-1]]
    seen = [0, 0]
    for a, b, n, k in product((1, 7), (2, 12), (2, 3), (-2, 0, 1, 4)):
        # y can be entirely instantaneous. Both z and x have positive width.
        y = 0 if sparse else 1
        shift = {(0, 'x'): a, (1, 'x'): b, (0, 'y'): -y, (1, 'y'): y,
                 (0, 'z'): 2, (1, 'z'): -1}
        role = {c: 'R' if c in ((0, 'y'), (1, 'z')) else 'W' for c in shift}
        rho = (12, 7)
        low, high = -rho[0]-b, a+rho[1]
        step = 3+2*y
        weight = n*(a-b+2*y) - step*k
        m = 0
        while low+2*y + step*m <= high-low:
            m += 1
        tail = k+n*m
        walk = (r + s*m)*n + (reverse(s) if tail >= 0 else s)*abs(tail)
        for rev in (False, True):
            result = realize(reverse(walk) if rev else walk, role, shift, small_gaps=True)
            assert bool(result) == ((-weight if rev else weight) < 0)
            if not result:
                continue
            ev, t, rf, mo = result
            points = [v + shift[i, x] for v, (i, _, x) in zip(t, ev)]
            reads = {}
            for u in range(0, len(ev), 2):
                i, _, x = ev[u]
                if x != 'x':
                    continue
                assert i == int(rev)
                reads[len(ev)] = u+1
                view = points[u+1] + F(1, 4)
                while view + rho[i] in t:
                    view = (view + points[u+1])/2
                assert t[u] < view + rho[i]
                ev.append((i, 'R', x))
                t.append(view + rho[i])
                points.append(view)
            assert len(reads) == n
            assert simulate(ev, t, points) == (rf | reads, mo)
            seen[rev] += n
    assert all(seen)
    print('Landing comparisons certified by the earlier writer', seen, 'zero column', sparse)


def sparse_tables():
    """Check the overlap argument for all 3-by-3 supports, including isolated cells."""
    cells = list(product(range(3), repeat=2))
    def boxes(m, n):
        return [set(product(rows, cols)) for rows in combinations(range(3), m)
                for cols in combinations(range(3), n)]
    rectangles = boxes(2, 2)
    for bits in product((False, True), repeat=len(cells)):
        active = {c for c, used in zip(cells, bits) if used}
        if len(active) < 2:
            continue
        measured = []
        for m, n, axis in [(2, 3, 1), (3, 2, 0)]:
            for box in boxes(m, n):
                if len({c[axis] for c in box & active}) >= 2:
                    measured.append(box)
        for pair in combinations(active, 2):
            assert any(set(pair) <= box for box in measured)
        known = [r for r in rectangles if any(r <= box for box in measured)]
        for r in rectangles:
            if r & active and r not in known:
                assert len(r & active) == 1
                assert any(r & active == other & active for other in known)

    # With at most one active cell, the two directions of message passing
    # distinguish its position and which of its delays are nonzero.
    signatures = set()
    for (a, x), (w, r) in product(cells, product((0, 1), repeat=2)):
        def delay(i, j, z):
            return (w*(i == a) + r*(j == a)) if z == x else 0
        signatures.add(tuple(delay(i, j, y) > delay(i, j, z)
                             for i, j, y, z in product(range(3), repeat=4)
                             if i != j and y != z))
    assert len(signatures) == 28
    print('All 3-by-3 active sets and', len(signatures), 'message-passing signatures')


def retime():
    rng = Random(523)
    for _ in range(500):
        n = 24
        ev = [(rng.randrange(3), rng.choice('RW'), rng.choice('xy')) for _ in range(n)]
        t = [F(32*rng.randrange(24) + e, 32) for e in range(n)]
        def special(e, k):
            return ev[e] == (0, k, 'x')
        def replay(clock, a, b):
            m = [s + (a if special(e, 'W') else -b if special(e, 'R') else 0)
                 for e, s in enumerate(clock)]
            history = simulate(ev, clock, m)
            assert history is not None
            return history
        # a=3, b=2 become a'=6, b'=1. Merge overlapping write intervals first.
        runs = []
        for s in sorted(t[e] for e in range(n) if special(e, 'W')):
            if runs and s < runs[-1][1]:
                runs[-1] = (runs[-1][0], s+3)
            else:
                runs.append((s, s+3))
        def change(s):
            covered = sum(max(0, min(s, hi)-lo) for lo, hi in runs)
            return 2*covered + (s-covered)/2
        assert replay(t, 3, 2) == replay(list(map(change, t)), 6, 1)
    print('Single delayed connection preserves all reads and write orders in 500 random retimings')


if __name__ == '__main__':
    comparisons()
    detours()
    detours(sparse=True)
    sparse_tables()
    retime()
