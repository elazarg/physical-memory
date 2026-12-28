"""Boundary cycles and independent forwarding checks for notes/TWOBYTWO.md."""

from itertools import combinations, product
from math import gcd
from random import Random

from ladder_check import simulate, solve


def cycles(p, q, limit):
    """Enumerate possible tight cycles, retaining only necessary local conditions.

    Start at a minimum time on A (simultaneously swap threads and locations
    if needed). At a visit the incoming operation is no later in program
    order than the outgoing one. No two visits have the same thread and time.
    """
    assert limit > 0 and limit % 2 == 0
    visits = {(0, 0)}
    writes, reads = [], []
    counts = [0, 0, 0]
    # Even ignoring all operations, the remaining steps must return to zero.
    reachable = [{0}]
    for _ in range(limit):
        reachable.append({s+d for s in reachable[-1] for d in (0, p, q, -p, -q) if s+d >= 0})

    def blocks(w, r):
        a, z, at, side = w
        b, y, start, end, part = r
        return a == b and z == y and (start < at < end or
                (at == end and side == 'in' and part == 'out'))

    def search(i, t, length, short):
        j = 1-i
        for x, sign in product(range(2), (0, 1, -1)):
            # Zero is write -> write. The others are source -> read and
            # read -> later write. One read interval is [start, end].
            reader = j if sign == 1 else i
            d = p if x == reader else q
            u = t + sign*d
            close = (j, u) == (0, 0)
            if u not in reachable[limit-length-1] or (not close and (j, u) in visits):
                continue
            new_w = []
            if sign >= 0:
                new_w.append((i, x, t, 'out'))
            if sign <= 0:
                new_w.append((j, x, u, 'in'))
            new_r = []
            if sign:
                new_r.append((reader, x, min(t, u), max(t, u), 'in' if sign > 0 else 'out'))

            if (any(blocks(w, r) for w in new_w for r in reads) or
                    any(blocks(w, r) for w in writes for r in new_r)):
                continue
            # Opposite readers at the same location with the same start
            # would each require their own write to be the earlier landing.
            if sign and any(b != reader and y == x and s == min(t, u)
                            for b, y, s, _, _ in reads):
                continue
            net = short + (sign if d == p else 0)
            if close:
                counts[1 + (net > 0) - (net < 0)] += 1
                continue
            visits.add((j, u))
            writes.extend(new_w)
            reads.extend(new_r)
            search(j, u, length+1, net)
            del writes[-len(new_w):]
            if new_r:
                reads.pop()
            visits.remove((j, u))

    search(0, 0, 0, 0)
    return counts


def boundaries(limit):
    # A non-identically-zero sum m*p-n*q=0 requires at least m+n edges.
    for p in range(1, limit):
        for q in range(p+1, min(2*p, limit-p)+1):
            if gcd(p, q) != 1:
                continue
            neg, zero, pos = cycles(p, q, limit)
            print(f'{q}/{p}, through {limit} changes of thread: {neg}, {zero}, {pos}')
            assert zero and not neg and bool(pos) == (q == 2*p)


def delays(p, q):
    return {(i, z): (p if i == j else q)-1 for i in range(2) for j, z in enumerate('xy')}


def threshold(k, rho, omega):
    """Ask the original forwarding solver about the tags, hiding landing order."""
    ev = [(0, kind, 'x') for kind in 'R' + 'WR'*(k-1)] + [(0, 'R', 'y')]
    b = len(ev)
    ev += [(1, 'W', 'y')] + [(1, 'W', 'x')]*k
    rf = {2*i: b+1+i for i in range(k)}
    rf[b-1] = None
    for slots in combinations(range(2*k-1), k-1):
        a_writes = iter(range(1, b-1, 2))
        b_writes = iter(range(b+1, b+1+k))
        order = tuple(next(a_writes if i in slots else b_writes) for i in range(2*k-1))
        mo = {'x': order, 'y': (b,)}
        if solve(ev, rf, mo, 'aniso', given=rho, given_omega=omega):
            return True
    return False


def thresholds():
    for k in (1, 2, 3):
        for q in (2, 3, 4, 5, 6, 7, 9, 10):
            rho = delays(3, q)
            assert threshold(k, rho, dict.fromkeys(rho, 1)) == (3*k < q)
            # Independently vary the write rectangle and both read delays.
            omega = {(0, 'x'): 2, (1, 'x'): 1, (0, 'y'): 1, (1, 'y'): 4}
            assert threshold(k, rho, omega) == (4*k < 4+q)
    print('48 integer thresholds with hidden landing order')


def transfer():
    rng = Random(191)
    for old, new in product((4, 5, 6), repeat=2):
        if old == new:
            continue
        for _ in range(20):
            # Simulate in one table, then solve from scratch in the other.
            # Integer times allow ties of a view with a landing.
            ev = [(rng.randrange(2), rng.choice('WR'), rng.choice('xy')) for _ in range(12)]
            t = sorted(rng.sample(range(21), len(ev)))
            rho = delays(3, old)
            m = [s + (1 if kind == 'W' else -rho[i, z])
                 for s, (i, kind, z) in zip(t, ev)]
            rf, mo = simulate(ev, t, m)
            assert solve(ev, rf, mo, 'aniso', given=delays(3, new), given_omega=dict.fromkeys(rho, 1))
    print('120 mixed schedules transferred with all landing orders')


def verdict(n, split, reads, order, p, q):
    """Solve the strict bounds between issue times, with equal write delays, with p = 60 and tiny strict gaps."""
    bounds = [(k, k+1, 1) for k in range(n-1) if k != split-1]
    for o in order:
        bounds += [(a, b, 1) for a, b in zip(o, o[1:])]
    for k, (z, source) in reads.items():
        d = 1000*(p if (k >= split) == z else q)
        o = order[z]
        nxt = o.index(source)+1 if source is not None else 0
        if source is not None and (source < split) != (k < split):
            bounds.append((source, k, d))
        if nxt < len(o):
            bounds.append((k, o[nxt], 1-d))
    t = [0]*n
    for _ in range(n+1):
        changed = False
        for a, b, c in bounds:
            if t[a]+c > t[b]:
                t[b] = t[a]+c
                changed = True
        if not changed:
            return True
    return False


def exhaustive(split, n):
    """All full executions with the first operations on A and the rest on B, without the reduction to cycles."""
    total = beyond = 0
    for ops in product(product((0, 1), 'WR'), repeat=n):
        writes = [[k for k, (z, kind) in enumerate(ops) if kind == 'W' and z == x] for x in (0, 1)]
        orders = []
        for w in writes:
            a = [k for k in w if k < split]
            b = [k for k in w if k >= split]
            merged = []
            for slots in combinations(range(len(w)), len(a)):
                left, right = iter(a), iter(b)
                merged.append([next(left if i in slots else right) for i in range(len(w))])
            orders.append(merged)
        where = [(k, z) for k, (z, kind) in enumerate(ops) if kind == 'R']
        for order in product(*orders):
            choices = []
            for k, z in where:
                own = [i for i, w in enumerate(order[z]) if (w < split) == (k < split) and w < k]
                first = own[-1] if own else -1
                choices.append([None if i < 0 else order[z][i] for i in range(first, len(order[z]))
                                if i < 0 or (order[z][i] < split) != (k < split) or order[z][i] < k])
            for sources in product(*choices):
                reads = {k: (z, s) for (k, z), s in zip(where, sources)}
                low, middle, two, above = (verdict(n, split, reads, order, 60, q) for q in (61, 90, 120, 126))
                assert low == middle == two
                total += 1
                beyond += two != above
    print(f'{total} executions of {split}+{n-split} operations, the same verdict for ratios 61/60, 3/2, 2;'
          f' {beyond} tell 2 from 21/10')
    return beyond


if __name__ == '__main__':
    boundaries(12)
    thresholds()
    transfer()
    # The smallest test for the end of the interval has seven operations, and it is unique up to symmetry.
    assert exhaustive(3, 6) == 0
    assert exhaustive(4, 7) == 1
