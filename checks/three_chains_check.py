"""Integer certificates for THREE-CHAINS, including the rotating windows."""
from argparse import ArgumentParser
from itertools import combinations

from circle_orders_check import canonical, certificate, crown, potentials, verify


def extend_width_three(n, orders):
    """Add maximal vertex n to a canonically labelled order on 0,...,n-1."""
    result = set()
    for r in orders:
        for mask in range(1 << n):
            if any(mask >> j & 1 and not (mask >> i & 1) for i, j in r):
                continue
            outside = [x for x in range(n) if not (mask >> x & 1)]
            if any((a, b) not in r and (a, c) not in r and (b, c) not in r
                   for a, b, c in combinations(outside, 3)):
                continue  # an antichain of four containing n
            result.add(canonical(n+1, r | {(x, n) for x in range(n) if mask >> x & 1}))
    return result


def covers(n, r, chain=()):
    """All partitions into at most three chains, up to colour permutation."""
    i = len(chain)
    if i == n:
        yield chain
        return
    for c in range(min(3, max(chain, default=-1)+2)):
        if all((j, i) in r for j in range(i) if chain[j] == c):
            yield from covers(n, r, chain+(c,))


def labels(n, r, chain):
    edges = [(i, j, 1-n*d) for i, a in enumerate(chain) for j, b in enumerate(chain)
             if i != j and (j, i) not in r
             for d in (-1, 0, 1, 2) if (a+d-b) % 3 == 0 and (d > 0 or (i, j) in r)]
    p = potentials(n, edges)
    u = [x+n*y for x, y in zip(p, chain)]
    for a, b in r:
        for z in range(n):
            if z not in (a, b) and (a, z) not in r and (z, b) not in r:
                assert 0 < (u[b]-u[a]) % (3*n) < (u[z]-u[a]) % (3*n)
    return u


def witness(n, r, chain):
    u = labels(n, r, chain)
    v = labels(n, r, [-c for c in chain])
    verify([(a+b, (a-b) % (6*n)) for a, b in zip(u, v)], r, 6*n, 2)


def windows(n):
    # Measure time in units of 1/16, so d = 1/4 takes four ticks.
    # Multiply time and space again by three for integral positions.
    def point(i, s):
        return 3*s, (16*i-s) % 48

    for i in range(3):
        for j, lag in [(i+1, 4), (i-1, 8)]:
            x = point(i, 0)[1]
            y = point(j, lag)[1]
            assert min(abs(x-y), 48-abs(x-y)) == 3*lag
    p, q, r = 72*n+1, 108*n-1, 120*n
    assert 6*n*3*4 < p < q < 9*n*3*4 < r < 6*n*3*8
    last = p
    # Reversing the physical orientation just permutes the names.
    for k in range(n):
        t = 72*n + 12 + 20*k
        assert t-last > 8
        pts = [point(i, t) for i in range(3)] + [point(i+1, t+6) for i in range(3)]
        verify(pts, crown(3), 48, 1)
        last = t+6
    assert q-last > 8


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ten', action='store_true', help='also enumerate through ten marks')
    args = parser.parse_args()
    orders = {frozenset()}
    totals = [1, 2, 5, 15, 55, 245, 1285, 7790, 53108, 397222]
    for n, total in enumerate(totals[:10 if args.ten else 7], 1):
        orders = extend_width_three(n-1, orders)
        assert len(orders) == total
        count = 0
        for r in orders:
            assert certificate(n, r) is not None
            before = count
            for chain in covers(n, r):
                witness(n, r, chain)
                count += 1
                if n > 7:
                    break
            assert before < count
        print(f'{n} events: {total} orders, {count} chain partitions checked', flush=True)
    for n in range(1, 101):
        windows(n)


if __name__ == '__main__':
    main()
