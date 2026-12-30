"""Finite tests of the source bounds in SOURCE-SIZE.md.

The graph enumeration compares lower bounds with attained costs. It does
not optimize over quantum operations. The rank test works over a finite
field and yields a one-sided certificate over the Gaussian integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

import numpy as np


def vertices(mask):
    """Singleton masks."""
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def families(n, *, trees=False):
    """Connected antichains of nonsingleton sources on [n]."""
    full = (1 << n)-1
    candidates = [h for h in range(full, 0, -1) if h.bit_count() >= 2]

    def visit(options, used, picked, cost):
        if used == full:
            if not trees or cost == n-1:
                yield picked
        for i,h in enumerate(options):
            more = cost + h.bit_count()-1
            if trees and more > n-1:
                continue
            keep = [a for a in options[i+1:] if a & h != a and
                    (not trees or (a & h).bit_count() < 2)]
            yield from visit(keep, used | h, picked+(h,), more)

    for sources in visit(candidates, 0, (), 0):
        seen = 1
        while True:
            larger = seen
            for h in sources:
                if h & larger:
                    larger |= h
            if larger == seen:
                break
            seen = larger
        if seen == full:
            yield sources


def bounds(n, sources):
    """Block bound, bound with the possible short senders, constructive upper."""
    full = (1 << n)-1
    if full in sources:
        return (n,)*4
    pair = {}
    for v in vertices(full):
        pair[v] = 0
        for h in sources:
            if v & h:
                pair[v] |= h

    @lru_cache(maxsize=None)
    def components(s):
        parts = []
        while s:
            front = s & -s
            part = 0
            while front:
                v = front & -front
                part |= v
                front = (front | pair[v]) & s & ~part
            parts.append(part)
            s ^= part
        return parts

    assert len(components(full)) == 1
    p = {v:len(components(full ^ v))-1 for v in vertices(full)}
    cuts = sum(v for v in p if p[v])
    kappa = max(h.bit_count()-(not h & cuts) for h in sources)
    lower = min(2*n-1, 2*n+sum(p.values())-kappa)
    local_lower = 2*n-1
    refined = 2*n-1
    # Enumerate all possible short sets and nonempty active source sets.
    for short in range(full):
        b = short.bit_count()
        if b < 2:
            continue
        hits = [h for h in sources if h & short == short and h != short]
        long = full ^ short
        if not hits or len(components(long)) != 1:
            continue
        for active in range(1,1 << len(hits)):
            meet, union = long, 0
            for bit in vertices(active):
                h = hits[bit.bit_length()-1]
                meet &= h
                union |= long & h
            groups = {}
            for c in vertices(long):
                g = sum(not (group & union) for group in components(long ^ c))
                groups[c] = 2 + max(0, g-bool(c & meet))
            total = b + sum(groups.values())
            local_lower = min(total, local_lower)
            if total >= refined:
                continue
            # Combine a set bound with the singleton bounds outside it.
            extra_needed = 0
            part = long
            while part:
                if part.bit_count()>1:
                    g = sum(not (group & union) for group in components(long ^ part))
                    extra_needed = max(extra_needed, g+2-sum(groups[c] for c in vertices(part)))
                part = (part-1)&long
            total += extra_needed
            # If all long words have two bits, test the common classical
            # sectors and the downstream obstruction separately.
            if total == 2*n-b and long.bit_count()>=3:
                if union.bit_count()!=1:
                    if all((h & long).bit_count()<=1 for h in sources if (h & short) == short):
                        total += 1
                else:
                    rest = long ^ union
                    if all((h & rest).bit_count()<=1 for h in sources if h & (short | union)):
                        total += 1
            refined = min(total, refined)

    @lru_cache(maxsize=None)
    def extra(reached):
        if reached == full:
            return 0
        return 1+min(extra(reached | h) for h in sources
                     if h & reached and h & ~reached)

    upper = min([2*n-1]+[2*n-h.bit_count()+extra(h) for h in sources])
    assert 2*n-max(h.bit_count() for h in sources)+1 <= lower <= local_lower <= refined <= upper, (
        n,sources,lower,local_lower,refined,upper)
    if sum(h.bit_count()-1 for h in sources) == n-1:
        # A connected incidence graph with one fewer edge than vertices.
        assert sum(p.values()) == len(sources)-1
        assert lower == upper == min(2*n-1, 2*n-kappa+len(sources)-1)
    components.cache_clear()
    extra.cache_clear()
    return lower, local_lower, refined, upper


def near_full(n, src):
    """Closed formula when k>=n-2, or k=2."""
    k = max(h.bit_count() for h in src)
    if k == 2:
        return 2*n-1
    if k == n:
        return n
    if k == n-1:
        return n+2
    assert k == n-2
    for h, j in product(src, repeat=2):
        if h.bit_count() == k and h & j and (h | j).bit_count() == n:
            return n+3
    return n+4


def check_networks():
    for n in range(3, 6):
        cnt = Counter()
        for src in families(n):
            base, cut, refined, high = bounds(n,src)
            assert refined == high == near_full(n, src)
            cnt[(base==high,cut==high,refined==high)] += 1
        assert cnt.total() == {3: 5, 4: 84, 5: 6348}[n]
        if n == 5:
            assert cnt[True, True, True] == 4103
            assert cnt[False, True, True] == 930
            assert cnt[False, False, True] == 1315
        print(n, 'senders, connected source antichains:', cnt.total(),
              'settled by blocks:', cnt[True,True,True],
              'further settled after deletion:', cnt[False,True,True],
              'further settled by the other tests:', cnt[False,False,True],
              'unsettled:', cnt[False,False,False])
    # Labelled incidence trees on the sender set.
    for n in range(3, 8):
        total = 0
        for src in families(n, trees=True):
            bounds(n,src)
            total += 1
        assert total == {3:4,4:29,5:311,6:4447,7:79745}[n]
        print(n, 'senders in incidence trees:', total)

    def numbered(n, *src):
        return bounds(n, tuple(sum(1 << (int(i)-1) for i in h) for h in src))
    assert numbered(5, '123','34','45') == (9,9,9,9)
    assert numbered(5, '123','34','45','51') == (8,9,9,9)
    assert numbered(5, '123','14','24','34','15','25','35','45') == (8,8,9,9)
    assert numbered(8, '1234','35','45','36','46','37','47','38','48') == (13,14,15,15)
    assert numbered(5, '123','345') == (8,8,8,8)
    assert numbered(6, '1234','345','56') == (10,10,10,10)

    for k in range(3, 8):
        root = (1 << k)-1
        for r in range(2, min(k, 5)+1):
            n = k+r
            tail = ((1 << r)-1) << k
            for b in range(1, min(k, 3)+1):
                pairs = tuple(i | j for i in vertices((1 << b)-1)
                              for j in vertices(tail))
                joined = (root, tail) + pairs
                assert bounds(n, joined)[2:] == (2*n-k+2,)*2
                if r <= 3 or b <= 2:
                    assert bounds(n, (root,) + pairs)[2:] == (min(2*n-1, k+3*r),)*2
                if r == 2:
                    for sources in [joined, (root, 1 | tail) + pairs]:
                        assert bounds(n, sources)[2:] == (near_full(n, sources),)*2



def row_ranks(matrix, prime):
    """Parallel modular Gaussian elimination, one matrix per first index."""
    m, height, width = matrix.shape
    matrices = matrix % prime
    reciprocals = np.array([pow(i,prime-2,prime) for i in range(prime)])
    rank = np.zeros(m, dtype=np.int64)
    for col in range(width):
        active = (matrices[:,:,col]!=0) & (np.arange(height)[None,:]>=rank[:,None])
        hit, = np.nonzero(active.any(axis=1))
        index = active[hit].argmax(axis=1)
        line = matrices[hit,index].copy()
        matrices[hit,index] = matrices[hit,rank[hit]]
        line = line*reciprocals[line[:,col],None] % prime
        matrices[hit] = (matrices[hit]-matrices[hit,:,col,None]*line[:,None,:]) % prime
        matrices[hit,rank[hit]] = line
        rank[hit] += 1
    return rank


def signs_at_two_groups():
    """Two groups with binary X,Y measurements and *all* sign tables.

    For setting z and outcome a, the wrong eigenvector of the qubit
    axis, tensored with the two local outcome vectors, must annihilate
    every matched state as a bra. The rows before normalization have
    entries in {1, -1, i, -i}. Reduce at i=16 mod 257.
    """
    p = 257
    assert (16**2+1)%p == 0
    bits = list(product([0,1],repeat=2))

    def bra(angle,minus):
        return np.array([1,(-1)**minus*pow(-16,angle,p)],dtype=np.int64)
    choices = []
    for z,a in product(bits,repeat=2):
        joint = np.kron(bra(z[0],a[0]),bra(z[1],a[1]))
        choices.append([np.kron(bra(sum(z),bad),joint)%p for bad in [1,0]])
    rows = np.array(choices)
    ranks = Counter()
    for base in range(0,2**16,1024):
        select = np.arange(base,base+1024)[:,None] >> np.arange(16) & 1
        results = row_ranks(rows[np.arange(16),select],p)
        ranks.update(map(int,results))
    assert ranks == {7: 8, 8: 65528}
    print('Two X,Y groups. Modular row ranks for all 65536 sign rules:',dict(ranks))


def rank_equality(g):
    """All shifts and phases in the extremal matching spaces.

    Take qubit basis states |0,x> + (-1)^q i^d |1,complement x>.
    Each setting dictates a sign for every local outcome independently
    of d. All basis overlaps are computed in Gaussian integers.
    """
    n = 1<<g
    phase = [1,1j,-1,-1j]
    labels = [(x,q) for x in range(n) for q in (0,1)]
    basis = []
    for d in [0,1]:
        columns = np.zeros((2*n,2*n),dtype=np.complex128)
        for j,(x,q) in enumerate(labels):
            columns[x,j]=1
            columns[n+(n-1-x),j]=phase[d+2*q]
        assert np.array_equal(columns.conj().T @ columns, 2*np.eye(2*n))
        basis.append(columns)
    # Each measurement result fixes one line. The measurement of the
    # matched qubit is along X,Y,-X,-Y according to d+|z|.
    for z in range(n):
        for x,q in labels:
            for a in range(n):
                top = phase[(-(z & x).bit_count()+2*(a & x).bit_count())%4]
                y = n-1-x
                bottom = phase[(-(z & y).bit_count()+2*(a & y).bit_count()+2*q)%4]
                # X,Y bras acting on the downstream sites.
                h = (-1)**(q+a.bit_count()+(z & x).bit_count()+z.bit_count())
                for d in [0,1]:
                    assert phase[d]*bottom == phase[(d+z.bit_count())%4]*h*top
    # Measurement at the sender uses the componentwise conjugate
    # basis for each setting. The two differ by one quarter turn.
    assert np.array_equal(basis[0][:n],basis[1][:n])
    assert np.array_equal(1j*basis[0][n:],basis[1][n:])
    print(g,'branches, matching spaces from a full basis of',2*n,'states.')


if __name__ == '__main__':
    check_networks()
    signs_at_two_groups()
    for k in range(1,7):
        rank_equality(k)
