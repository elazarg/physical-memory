"""Exact knowledge after one round. See SENDERS.md.

Given a list of edges and local inputs, labels are arbitrary hashable
values. inputs[c][h], prior[i][h] and goals[i][h] name the initial
sender class, initial observer class, and final observer class.
views[i] names the senders whose messages that observer receives.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from random import Random

if __package__:
    from .disclosure_check import common, partition, pooled, projects
else:
    from disclosure_check import common, partition, pooled, projects


def graph(n, edges):
    neighbors = [set() for _ in range(n)]
    for c,d in edges:
        neighbors[c].add(d)
        neighbors[d].add(c)
    return neighbors


def components(neighbors, view):
    """Drop absent vertices before looking for paths."""
    left = set(view)
    while left:
        block = {min(left)}
        while True:
            more = set().union(*(neighbors[v] for v in block)) & (left - block)
            if not more:
                break
            block.update(more)
        left -= block
        yield tuple(sorted(block))


def labels(edges, inputs, views, prior, goals):
    """Return the class label to be encoded by each block, or None on failure."""
    n = len(goals[0]) if goals else 0
    if (not n or len(views) != len(prior) or len(views) != len(goals) or
            any(len(p) != n for group in (inputs, prior, goals) for p in group)):
        raise ValueError('Expected nonempty input and observer sets and matching dimensions')
    neighbors = graph(len(inputs), edges)
    targets = [partition(p) for p in goals]
    out = {}
    for view, base, goal in zip(views, prior, targets, strict=True):
        record = [base]
        for block in components(neighbors, view):
            if block not in out:
                local = pooled([inputs[c] for c in block], n)
                allowed = [t for v,t in zip(views, targets) if set(block) <= set(v)]
                out[block] = common([local] + allowed, n)
            record.append(out[block])
        if pooled(record, n) != goal:
            return None
    return out


# Group programs over five letters. Each factor consists of an owner, the
# local label to test, and a permutation if that comparison succeeds.
ONE = tuple(range(5))
SYM = list(permutations(ONE))


def mul(p, q):
    return tuple(p[j] for j in q)


def inv(p):
    return tuple(p.index(j) for j in ONE)


def cycle(a, b, c):
    p = list(ONE)
    p[a], p[b], p[c] = b, c, a
    return tuple(p)


MARK = cycle(0,1,3)


def reverse_word(word):
    return [(c, v, inv(p)) for c,v,p in reversed(word)]


def equal_tuple(pairs, a=0, b=1, c=3):
    if len(pairs) == 1:
        owner, value = pairs[0]
        return [(owner, value, cycle(a,b,c))]
    half = len(pairs)//2
    d,e = sorted(set(ONE)-{a,b,c})
    u = equal_tuple(pairs[:half], a,b,d)
    v = equal_tuple(pairs[half:], a,c,e)
    return u + v + reverse_word(u) + reverse_word(v)


def path(neighbors, block, u, v):
    prev = {u: None}
    queue = deque([u])
    while v not in prev:
        x = queue.popleft()
        for y in sorted(neighbors[x].intersection(block).difference(prev)):
            queue.append(y)
            prev[y] = x
    walk = []
    while v is not None:
        walk.append(v)
        v = prev[v]
    return walk[::-1]


def compile_bit(neighbors, block, inputs, values):
    """One product for a bit constant on tuples of local input labels."""
    table = {}
    for h, b in enumerate(values):
        t = tuple((c, inputs[c][h]) for c in block)
        assert table.setdefault(t,b) == b
    factors = [f for t, b in table.items() if b for f in equal_tuple(t)]
    if not factors:
        factors = [(c, None, ONE) for c in block]
    routed = []
    for f in factors:
        if routed:
            u, v = routed[-1][0], f[0]
            routed.extend((j,None,ONE) for j in path(neighbors, block, u, v)[1:-1])
        routed.append(f)
    assert {c for c,_,_ in routed} == set(block)
    assert all(c == d or d in neighbors[c] for (c,_,_), (d,_,_) in zip(routed, routed[1:]))
    return routed


def factors(word, inputs, h):
    return [p if inputs[c][h] == x else ONE for c,x,p in word]


def multiply(seq):
    value = ONE
    for p in seq:
        value = mul(value, p)
    return value


def transmit(seq, pads):
    # Each pad occurs only at its two adjacent owners.
    return [mul(inv(l),mul(g,r)) for g,l,r in zip(seq, [ONE]+pads, pads+[ONE], strict=True)]


def compatible(seq, seen):
    """Fill missed positions, then recover pads and recompute the actual messages."""
    ys = [seen.get(j, ONE) for j in range(len(seq))]
    k = next((j for j in range(len(seq)) if j not in seen), None)
    if k is not None:
        ys[k] = mul(inv(multiply(ys[:k])),mul(multiply(seq),inv(multiply(ys[k+1:]))))
    left = ONE
    pads = []
    for g,y in zip(seq, ys, strict=True):
        left = mul(inv(g),mul(left,y))
        pads.append(left)
    if pads[-1] != ONE:
        return False
    assert transmit(seq, pads[:-1]) == ys
    return True


def three_bits():
    # Bob has no private input. Enumerate all four independent pad pairs.
    rows = list(product(range(2), repeat=2))
    x,y = zip(*rows)
    z = tuple(a^b for a,b in rows)
    nothing = (0,)*4
    inputs = [x, nothing, y]
    edges = [(0,1),(1,2)]
    views = [set(S) for k in range(4) for S in combinations(range(3), k)]
    goals = [nothing]*7 + [z]
    base = [nothing]*8
    assert labels(edges, inputs, views, base, goals) is not None
    histories, words = zip(*[(h,(a^r,r^s,b^s)) for h,(a,b) in enumerate(rows)
                            for r,s in product(range(2),repeat=2)])
    for S, goal in zip(views, goals):
        rec = partition(tuple(w[i] for i in sorted(S)) for w in words)
        assert projects(histories, rec, goal)
        counts = [Counter(t for k,t in zip(histories,rec) if h == k) for h in range(4)]
        for h,k in combinations(range(4),2):
            assert (counts[h] == counts[k]) == (goal[h] == goal[k])
    assert labels(edges, inputs, [{0,2}], [nothing], [z]) is None
    assert labels(edges+[(0,2)], inputs, [{0,2}], [nothing], [z]) is not None
    # With every input pair allowed, no nonconstant function of one input
    # alone can be a function of parity. Two independent sources fail.
    assert labels([], inputs, views, base, goals) is None
    # Three recipients of one message, with different prior knowledge.
    target = [(0,0,1),(0,1,1),(0,1,2)]
    prior = [(0,0,1),(0,1,1),(0,1,0)]
    assert labels([], [range(3)], [{0}]*3, prior, target) is None
    assert labels([], [range(3)], [{0}]*3, prior, prior) is not None
    print('Path example, all observation subsets, and the obstruction with prior information passed.')


def compile_tests():
    rng = Random(731)
    # Each bit is local to one sender. A path forces non-adjacent owners
    # of consecutive factors to use identity factors at intervening sites.
    count = 0
    for n in range(1,5):
        rows = list(product(range(2),repeat=n))
        inputs = list(zip(*rows))
        neighbors = graph(n, [(i,i+1) for i in range(n-1)])
        block = tuple(range(n))
        if n <= 2:
            functions = product(range(2), repeat=len(rows))
        else:
            functions = [[0]*len(rows), [1]*len(rows), [sum(row)%2 for row in rows],
                         [int(all(row)) for row in rows], [rng.randrange(2) for _ in rows]]
        for values in functions:
            word = compile_bit(neighbors, block, inputs, values)
            seqs = [factors(word, inputs, h) for h in range(len(rows))]
            assert [multiply(s) for s in seqs] == [MARK if b else ONE for b in values]
            h = rng.randrange(len(rows))
            actual = transmit(seqs[h], [rng.choice(SYM) for _ in range(len(word)-1)])
            assert multiply(actual) == multiply(seqs[h])
            for missing in [None, *block]:
                seen = {j: y for j,y in enumerate(actual) if word[j][0] != missing}
                for k, seq in enumerate(seqs):
                    assert compatible(seq, seen) == (missing is not None or values[h] == values[k])
            count += 1
    print(f'{count} group programs on paths passed, including reconstruction with a missing sender.')


if __name__ == '__main__':
    three_bits()
    compile_tests()
