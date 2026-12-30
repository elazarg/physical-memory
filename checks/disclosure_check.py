"""Classical knowledge from fixed audiences. See KNOWLEDGE.md and DISCLOSURE.md.

Use a tuple of class names, one per input, for each equivalence relation.
Examples enumerate possible records, without assigning them probabilities.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import cos, dist, pi, sin

if __package__:
    from .knowledge_check import arrives, interval
else:
    from knowledge_check import arrives, interval


def partition(labels):
    classes = {}
    return tuple(classes.setdefault(x, len(classes)) for x in labels)


def pooled(parts, size):
    return partition(tuple(p[h] for p in parts) for h in range(size))


def common(parts, size):
    """Undirected reachability along each observer's indistinguishability."""
    labels = list(range(size))
    for p in parts:
        first = {}
        for h, value in enumerate(p):
            k = first.setdefault(value, h)
            if labels[k] != labels[h]:
                old = labels[h]
                labels = [labels[k] if v == old else v for v in labels]
    return partition(labels)


def projects(inputs, records, target):
    """Each record must be compatible with precisely the requested input class."""
    compatible = defaultdict(set)
    classes = defaultdict(set)
    for h, goal in enumerate(target):
        classes[goal].add(h)
    for h, record in zip(inputs, records, strict=True):
        compatible[record].add(h)
    return (set(inputs) == set(range(len(target))) and
            all(compatible[r] == classes[target[h]] for h, r in zip(inputs, records)))


def line(n):
    """Place one prefix and one suffix register per gap, all with slack."""
    cuts = [(2*i-n+1, n+2) for i in range(n)]
    windows = [interval((0,0), q) for q in cuts]
    sites = [0] if n == 1 else [(a[side]+b[side])/2
                                for a, b in zip(windows, windows[1:]) for side in (0,1)]
    groups = [frozenset(i for i, q in enumerate(cuts) if arrives((0,0), q, m)) for m in sites]
    for i in range(n-1):
        assert groups[2*i] == set(range(i+1))
        assert groups[2*i+1] == set(range(i+1,n))
    return groups


def deterministic(parts, groups):
    n, size = len(parts), len(parts[0])
    words = [common([parts[i] for i in g], size) for g in groups]
    return tuple(pooled([w for w, g in zip(words, groups) if i in g], size) for i in range(n))


def split(parts):
    """Encode an arbitrary target on the line and enumerate its hidden choices."""
    n, size = len(parts), len(parts[0])
    groups = line(n)
    assert n >= 2
    # Endpoint labels are visible only there. Split each interior label
    # into a pair summing to it modulo the number of classes.
    moduli = [len(set(row)) for row in parts[1:-1]]
    inputs, packets = [], []
    for h in range(size):
        for r in product(*(range(m) for m in moduli)):
            words = [None]*len(groups)
            words[0], words[-1] = parts[0][h], parts[-1][h]
            for i, (key, m) in enumerate(zip(r, moduli), 1):
                words[2*i] = key
                words[2*i-1] = (parts[i][h]-key) % m
            assert None not in words
            inputs.append(h)
            packets.append(tuple(words))
    actual = [partition(tuple(w for w,g in zip(p, groups) if i in g) for p in packets)
              for i in range(n)]
    assert len(set(zip(inputs, packets))) == len(inputs)
    return inputs, actual


def check_split(parts):
    inputs, actual = split(parts)
    n, size = len(parts), len(parts[0])
    ok = True
    for k in range(1, n+1):
        for g in combinations(range(n), k):
            conc = [actual[i] for i in g]
            goal = [parts[i] for i in g]
            assert projects(inputs, common(conc, len(inputs)), common(goal, size))
            records = pooled(conc, len(inputs))
            # This code discloses exactly the labels between the extreme readers.
            hull = pooled(parts[g[0]:g[-1]+1], size)
            assert projects(inputs, records, hull)
            ok &= projects(inputs, records, pooled(goal, size))
    return ok


def consecutive(parts):
    for h, k in combinations(range(len(parts[0])), 2):
        indist = [i for i,p in enumerate(parts) if p[h] == p[k]]
        if indist and indist[-1] - indist[0] + 1 != len(indist):
            return False
    return True


def all_triples():
    # Every possible single-channel function induces a partition. For
    # three inputs there are just five of them, whatever alphabet is used.
    labels = {partition(q) for q in product(range(3), repeat=3)}
    groups = line(3) + [frozenset(range(3))]
    exhaustive = {tuple(pooled([w for g,w in zip(groups, words) if i in g], 3)
                        for i in range(3)) for words in product(labels, repeat=5)}
    possible = 0
    total = 0
    for parts in product(labels, repeat=3):
        pure = deterministic(parts, groups) == parts
        assert (parts in exhaustive) == pure
        full = check_split(parts)
        assert full == consecutive(parts)
        assert not pure or full
        possible += full
        total += 1
    print(f'{total} targets for three readers on three inputs. {len(exhaustive)} deterministic, '
          f'{possible} with coins and pooling, all with coins for individual and common knowledge.')


def direct_order(parts):
    """Independent test. Send every permitted Boolean function to every audience."""
    n, size = len(parts), len(parts[0])
    pairs = list(combinations(range(size), 2))
    groups = line(n) + [range(n)]
    hidden = [{(h,k) for h,k in pairs if p[h] == p[k]} for p in parts]
    visible = [set() for _ in parts]
    for f in product(range(2), repeat=size):
        split_pairs = {(h,k) for h,k in pairs if f[h] != f[k]}
        for g in groups:
            if all(split_pairs.isdisjoint(hidden[i]) for i in g):
                for i in g:
                    visible[i].update(split_pairs)
    return all(v == set(pairs) - h for v,h in zip(visible,hidden))


def reader_orders():
    sizes = []
    for size in range(1, 5):
        labels = {partition(q) for q in product(range(size), repeat=size)}
        tested = 0
        for parts in combinations_with_replacement(labels, 3):
            if any(len(set(zip(*pair))) < size for pair in combinations(parts, 2)):
                continue
            # Reversing the line preserves feasibility.
            good = [direct_order(parts[i:]+parts[:i]) for i in range(3)]
            assert sum(good) in (0, 3), (parts, good)
            tested += 1
        sizes.append(tested)
    # A, B, C and two neutral readers. Check all positions of the bystanders.
    parts = ((0,0,1,1,2), (0,1,2,3,3), (0,1,0,2,1), tuple(range(5)), tuple(range(5)))
    groups = line(5)
    count = 0
    for order in permutations(range(5)):
        a,b,c = (order.index(i) for i in range(3))
        target = tuple(parts[i] for i in order)
        assert consecutive(target)
        good = a < b < c or c < b < a
        assert direct_order(target) == good == (deterministic(target, groups) == target)
        count += good
    assert count == 40
    print(f'Betweenness forces 40 of 120 orders. Smaller disjoint triples tested by size: {sizes}.')


def forests():
    """Each observer confuses exactly the two endpoints of one edge."""
    edges = list(combinations(range(4), 2))
    part = {(a,b): partition(a if v == b else v for v in range(4)) for a,b in edges}
    count = 0
    for k in range(1, len(edges)+1):
        groups = line(k) + [frozenset(range(k))]
        for order in permutations(edges, k):
            # Compute acyclicity by deleting leaves. No joins enter this test.
            left = order
            while left:
                degrees = [sum(v in e for e in left) for v in range(4)]
                if 1 not in degrees:
                    break
                left = [e for e in left if degrees.index(1) not in e]
            parts = tuple(part[e] for e in order)
            assert consecutive(parts)
            assert direct_order(parts) == (not left) == (deterministic(parts, groups) == parts)
            count += 1
    print(f'All {count} nonempty ordered lists of distinct pairs on four inputs passed.')


def examples():
    rows = list(product(range(2), repeat=3))
    x, y, z = zip(*rows)
    assert deterministic((x,), line(1)) == (x,)
    cases = [(pooled([x,y], 8), True, True),
             (tuple(a^b for a,b in zip(x,y)), False, True),
             (z, False, False)]
    for mid, pure, pooled_ok in cases:
        parts = (x, mid, y)
        assert (deterministic(parts, line(3)) == parts) == pure
        assert check_split(parts) == pooled_ok
    for n in range(2, 7):
        targets = tuple(zip(*product(range(2), repeat=n)))
        ids, records = split(targets)
        assert len(ids) == 2**n * 2**(n-2)
        assert len(line(n)) == 2*n-2
        assert all(projects(ids, r, t) for r,t in zip(records, targets))
        assert pooled([records[0], records[-1]], len(ids)) == tuple(range(len(ids)))
    print('Three-reader examples and the optimal individual construction for 2 to 6 readers passed.')


def depth():
    # The view graph is a path, with one loop per play. A fact failing
    # only at the last play loses one more play per level of "everyone knows".
    for n in range(1, 25):
        rows = [((k+1)//2, k//2) for k in range(n+1)]
        a, b = zip(*rows)
        truth = [k < n for k in range(n+1)]
        for d in range(n+1):
            assert truth == [k < n-d for k in range(n+1)]
            truth = [all(truth[j] for j in range(n+1) if a[i] == a[j] or b[i] == b[j])
                     for i in range(n+1)]
        assert common([a,b], n+1) == (0,)*(n+1)
    print('Alternating view paths with 1 to 24 edges passed.')


def two_reader_tables():
    """Compare ordered nesting, components and the diameter for every support."""
    total = 0
    for m in range(2, 5):
        for n in range(1, m + 1):
            pairs = list(product(range(m), range(n)))
            first = [sum(1 << j for j, (a,b) in enumerate(pairs) if x == a) for x,y in pairs]
            second = [sum(1 << j for j, (a,b) in enumerate(pairs) if y == b) for x,y in pairs]

            def extend(view, bits):
                # Bit i represents a play. The union ranges over the plays still possible.
                out = 0
                while bits:
                    bit = bits & -bits
                    out |= view[bit.bit_length()-1]
                    bits ^= bit
                return out

            # Precompute the two one-step images before restricting to allowed plays.
            a = [extend(first, s) for s in range(1 << len(pairs))]
            b = [extend(second, s) for s in range(1 << len(pairs))]
            worst, ordered = 0, [0, 0]
            for support in range(1, 1 << len(pairs)):
                remaining = support
                commute = collapse = complete = True
                while remaining:
                    start = remaining & -remaining
                    remaining ^= start
                    ab = b[a[start] & support] & support
                    ba = a[b[start] & support] & support
                    reached = start
                    d = 0
                    while (more := (a[reached] | b[reached]) & support) != reached:
                        reached = more
                        d += 1
                    worst = max(worst, d)
                    # Starting with either reader, stop when the alternating
                    # sequence has covered every play in this component.
                    for i, order in enumerate(((a, b), (b, a))):
                        seen = start
                        length = 0
                        while seen != reached:
                            seen = order[length % 2][seen] & support
                            length += 1
                            assert length <= d + 1
                        ordered[i] = max(ordered[i], length)
                    commute &= ab == ba
                    collapse &= ab == reached
                    # All row/column combinations of this component are present.
                    complete &= (a[reached] & b[reached]) == reached
                assert commute == collapse == complete
                total += 1
            assert worst == (2*n - 2 if m == n else 2*n - 1)
            assert ordered == [min(2*m - 1, 2*n), min(2*n - 1, 2*m)]
    print(f'Commutation, ordered nesting and sharp depths checked on {total} nonempty tables.')


def plane():
    # Numerical checks of strict witnesses only. The continuous coverage
    # argument and the result for arbitrary n are in DISCLOSURE.md.
    for n in range(3, 65):
        r = cos(4*pi/(3*n))
        v = [(cos(2*pi*i/n), sin(2*pi*i/n)) for i in range(n)]
        ring = [(r*x,r*y) for x,y in v]
        rho = .5 - .01/n**2
        assert cos(2*pi/n) < r < cos(pi/n)
        for i,(x,y) in enumerate(v):
            m = rho*x, rho*y
            assert 2*rho < 1
            assert all((rho + dist(m,p) < 1) == (i == j) for j,p in enumerate(ring))
    print('Strict individual witnesses on rings of 3 to 64 sites passed numerically.')


if __name__ == '__main__':
    depth()
    two_reader_tables()
    examples()
    all_triples()
    reader_orders()
    forests()
    plane()
