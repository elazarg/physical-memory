"""Finite executions and path certificates for REPLIES.md."""
from fractions import Fraction as F
from itertools import product
from random import Random

from forward_check import embedding, issue_graph, moving
from ladder_check import Rel, acyclic, executions, programs, tc, test, union


def all_wait(x):
    history = tc(union(x.po, x.mor, x.rfr))
    return (all(not row >> i & 1 for i, row in enumerate(history))
            and all(not (history[w] >> r & 1 and x.fr[r] >> w & 1)
                    for r in x.rf for w in range(x.n)))


def after_reply(x, waits, witness=False):
    if not x.coherent():
        return False
    extra = [(x.n+w, j) for w in waits for j in range(x.n) if x.po[w] >> j & 1]
    graph = issue_graph(x)
    for u, v in extra:
        graph[u] |= 1 << v
    if not acyclic(graph):
        return False
    paths = tc(graph)
    for w in range(x.n):
        if any(x.mor[w] >> v & 1 and paths[v] >> (x.n+w) & 1 for v in range(x.n)):
            return False
        if any(x.fr[r] >> w & 1 and paths[x.n+w] >> r & 1 for r in x.rf):
            return False
    if witness:
        embedding(x, extra=extra)
    return True


def cases():
    base = Rel(*test([['Wx1', 'Ry0'], ['Wy1', 'Rx0']]))
    assert all_wait(base) and not base.sc()
    for order in ['12', '21']:
        x = Rel(*test([['Wx1', 'Wz1', 'Ry0'], ['Wy1', 'Wz2', 'Rx0']], z=order))
        assert moving(x) and x.sra() and not all_wait(x)
        assert not after_reply(x, [0, 1, 3, 4])
    n = partial = realized = 0
    for shape in [(2, 2), (2, 1, 1), (3, 2), (2, 2, 1), (3, 3)]:
        for program in programs(shape, 'xy'):
            for case in executions(program):
                x = Rel(*case)
                writes = [w for w in range(x.n) if x.W >> w & 1]
                assert all_wait(x) == after_reply(x, writes)
                assert not x.sc() or all_wait(x)
                assert not all_wait(x) or x.sra()
                if all(len({x.ev[i][0] for i in row}) <= 1 for row in x.mo.values()):
                    assert all_wait(x) == x.ra()
                n += 1
                if sum(shape) <= 5:
                    active = [w for w in writes if x.po[w]]
                    for bits in product((0, 1), repeat=len(active)):
                        waits = [i for i, b in zip(active, bits) if b]
                        possible = after_reply(x, waits, True)
                        assert possible or not all_wait(x)
                        assert not possible or moving(x)
                        realized += possible
                        partial += 1
    print(n, 'full executions,', partial, 'choices of waits,', realized, 'network witnesses')


def bank(rng):
    # Generate an interleaving. Fences and indivisible updates can run
    # only with the local queue empty. Tags are unique operation times.
    count, steps = 3, 60
    queue = [[] for _ in range(count)]
    memory = [None, None]
    rows = [[] for _ in range(count)]
    issue = {}
    landing = {}
    for s in range(1, steps+1):
        i = rng.randrange(count)
        k = rng.choice('WWRCC' if queue[i] else 'WRFU')
        reg = rng.randrange(2)
        if k == 'C':
            stamp, loc = queue[i].pop(0)
            memory[loc] = stamp
            landing[stamp] = s
            continue
        own = next((t for t, x in reversed(queue[i]) if x == reg), None)
        value = memory[reg] if own is None else own
        rows[i].append((s, k, reg, value))
        issue[s] = (i, reg)
        if k == 'W':
            queue[i].append((s, reg))
        if k in 'UF':
            assert not queue[i]
            landing[s] = s
        if k == 'U':
            memory[reg] = s
    for q in queue:
        for stamp, _ in q:
            steps += 1
            landing[stamp] = steps
    for i, row in enumerate(rows):
        anchors = [s for s, k, _, _ in row if k != 'R']
        prior = []
        t = d = None
        for s, k, loc, value in row:
            a = max((x for x in anchors if x <= s), default=None)
            b = min((x for x in anchors if x >= s), default=None)
            if a is None or b is None or a == b:
                x = a if a is not None else b
                end = s if x is None else s+(landing[x]-x)
            else:
                end = landing[a]+F(s-a, b-a)*(landing[b]-landing[a])
            t1, d1 = F(s+end, 2), F(end-s, 2)
            assert d1 >= 0 and t1-d1 == s
            if t is not None:
                assert abs(d1-d) < t1-t
            if k != 'R':
                assert t1+d1 == landing[s]
            if k in 'FU':
                assert d1 == 0 and all(landing[w] < s for w in prior)
            if k in 'RU':
                available = [w for w in landing if issue[w][1] == loc and
                             (landing[w] < s or w in prior) and
                             any(x == w and op in 'WU' for x, op, _, _ in rows[issue[w][0]])]
                assert max(available, key=landing.get, default=None) == value
            if k in 'WU':
                prior.append(s)
            t, d = t1, d1


if __name__ == '__main__':
    cases()
    rng = Random(4825)
    for _ in range(300):
        bank(rng)
    print('300 queue runs with fences and atomic updates interpolated exactly')
