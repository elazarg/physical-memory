"""Small exact cases of MARGINALS.md.

The finite-field computations test actual generator matrices and their
duals. The exhaustive pattern checks test the formula, without sampling
a code for each of the families.
"""
from itertools import combinations
from math import isqrt
import numpy as np


P = 65537
assert all(P % k for k in range(2, isqrt(P)+1))
RNG = np.random.default_rng(314159)


def echelon(a):
    a = a.copy()
    i = 0
    pivots = []
    for j in range(a.shape[1]):
        if i == a.shape[0]:
            break
        nz = np.flatnonzero(a[i:,j])
        if not len(nz):
            continue
        k = i+nz[0]
        a[[i,k]] = a[[k,i]]
        a[i] = (a[i]*pow(int(a[i,j]), -1, P)) % P
        col = a[:,j].copy()
        col[i] = 0
        a = (a - col[:,None]*a[i]) % P
        pivots.append(j)
        i += 1
    return a, pivots


def dual(a):
    r,b = echelon(a)
    assert len(b) == len(a)
    free = [x for x in range(a.shape[1]) if x not in b]
    h = np.zeros((len(free), a.shape[1]), dtype=np.int64)
    h[:,free] = np.eye(len(free), dtype=np.int64)
    h[:,b] = -r[:,free].T % P
    assert np.all((h @ a.T) % P == 0)
    return h


def masks(n, k):
    return [sum(1 << i for i in c) for c in combinations(range(n),k)]


def count(rows, s):
    return sum(t & s == t for t in rows)


def formula(sizes, rows):
    m = sum(sizes)//2
    whole = (1 << len(sizes))-1
    assert 2*m == sum(sizes) and m >= len(rows)
    assert all(0 < t <= whole for t in rows)
    assert all(s >= 2*sum((t>>i) & 1 for t in rows) for i,s in enumerate(sizes))
    h = []
    for x in range(whole+1):
        l = sum(a for i,a in enumerate(sizes) if (x>>i) & 1)
        h.append(max(count(rows,x),l-m+count(rows,whole ^ x)))
    return h


def matrices(sizes, rows):
    """Find and verify one witness over a fixed prime, using no floats."""
    target = formula(sizes, rows)
    n,m = len(sizes),sum(sizes)//2
    blocks = np.repeat(np.arange(n),sizes)
    # Put the constraints on distinct coordinates of each physical site.
    coords = [iter(np.flatnonzero(blocks == i)) for i in range(n)]
    E,H = np.zeros((2,len(rows),2*m), dtype=np.int64)
    for k,row in enumerate(rows):
        for i in range(n):
            if row & (1 << i):
                E[k,next(coords[i])] = 1
                H[k,next(coords[i])] = 1
    return extension(sizes, E, H, target)


def extension(sizes, E, H, target):
    """Choose a simultaneous extension of two given orthogonal spaces."""
    n,m = len(sizes),sum(sizes)//2
    blocks = np.repeat(np.arange(n),sizes)
    assert P > (2 << n)+1 and len(target) == 1 << n
    assert E.shape == H.shape and E.shape[1] == 2*m
    assert len(E) <= m and len(echelon(E)[1]) == len(E)
    assert np.all((E @ H.T) % P == 0)
    reduced,pivots = echelon(H)
    assert len(pivots) == len(H)
    for _ in range(5):
        extra = RNG.integers(0,P,size=(m-len(E),2*m), dtype=np.int64)
        extra[:,pivots] -= extra @ reduced.T
        C = np.vstack((E,extra % P))
        if len(echelon(C)[1]) != m:
            continue
        D = dual(C)
        assert np.all((H @ C.T) % P == 0)
        inside = []
        for mat in [C,D]:
            # Project the rows onto the complementary set and find the kernel.
            inside.append([m-len(echelon(mat[:,((1 << blocks) & s) == 0])[1])
                           for s in range(1 << n)])
        if inside[0] == inside[1] == target:
            return inside[0]
    raise AssertionError((sizes,len(E)))


def codes(n,b):
    """Prescribe every possible choice of b-site successes at this size."""
    full = (1 << n)-1
    tests = masks(n,b)
    cases = 1 << len(tests)
    total = 0
    for chosen in range(cases):
        ok = {test for i,test in enumerate(tests) if (chosen >> i) & 1}
        ref = 1 << n
        wanted = {t for t in range(full+1) if t.bit_count() < b} | ok
        def check(sizes,rows,actual):
            h = matrices(sizes,rows) if actual else formula(sizes,rows)
            assert h[ref] == 0
            assert {t for t in range(full+1) if h[t] == h[t|ref]} == wanted
        rows = [v for t in tests if t not in ok for v in (t|ref,t ^ full)]
        l = 2*max(2,len(rows))
        # At the usual dimension. Use actual matrices on the small cases
        # and on one representative path complement for five sites.
        check([l]*n+[l*(n-2*b)], rows,
              n <= 3 or (n == 5 and len(rows) == 6 and chosen == 127))
        if ok and all(a & b for a,b in combinations(ok,2)):
            incidence(n,b,ok,n <= 4 or len(ok) == 4)
            total += 1
    print(f'n={n}, b={b}: {cases} boundary patterns, {total} nonempty intersecting families.')


def all_ideals():
    """All downward-closed nonempty families on five sites up to size two."""
    n,b = 5,2
    ref = 1 << n
    full = ref-1
    total = actual = 0
    for singles in range(ref):
        pairs = [x for x in masks(n,b) if x & singles == x]
        for selection in range(1 << len(pairs)):
            wanted = {0} | {x for x in masks(n,1) if x & singles}
            wanted |= {x for j,x in enumerate(pairs) if (selection >> j) & 1}
            # Physical halves on the other side must be bad exactly
            # when the corresponding two-site erasure must fail.
            rows = [ref|x for x in masks(n,1) if x not in wanted]
            for x in masks(n,b):
                if x in wanted:
                    continue
                if count(rows,ref|x) == 0:
                    rows.append(ref|x)
                rows.extend([full ^ x]*count(rows,ref|x))
            L = 2*max(1,len(rows))
            sizes = [L]*(n+1)
            if singles in (7,14,15) and selection == (1 << len(pairs))-1:
                h = matrices(sizes,rows)
                actual += 1
            else:
                h = formula(sizes,rows)
            assert h[ref] == 0
            assert {x for x in range(ref) if h[x] == h[x|ref]} == wanted
            assert {x for x in range(ref) if h[x] == 0} == {
                x for x in range(ref) if x.bit_count() < n-b
                or x.bit_count() == n-b and (full ^ x) in wanted}
            total += 1
    assert total == 1450
    print(f'All {total} nonempty ideals through size two on five sites, '
          f'with actual matrices for {actual}.')


def incidence(n,b,losses,actual):
    """Use one coordinate per incidence, paired with a zero-sum row."""
    full = (1 << n)-1
    L = max(2,max(sum(bool(x>>i & 1) for x in losses) for i in range(n)),
            1+max(count(losses,full ^ x) for x in masks(n,b-1)),
            max(count(losses,x) for x in masks(n,b+1)))
    assert L <= len(losses)+1 and len(losses) <= b*L-1
    sizes = [L]*n+[(n-2*b)*L+2]
    half = (n-b)*L+1
    assert sum(sizes) == 2*half
    target = []
    for t in range(2 << n):
        length = L*(t & full).bit_count()+sizes[-1]*(t>>n)
        target.append(max(count(losses,t),length-half+count(losses,t ^ full)))
    assert target[1 << n] == 0
    assert {x for x in range(full+1) if target[x] == target[x+(1 << n)]} == (
        {x for x in range(full+1) if x.bit_count()<b} | set(losses))
    if not actual:
        return
    E,H = np.zeros((2,len(losses),2*half), dtype=np.int64)
    allocated = [0]*n
    for j,x in enumerate(sorted(losses)):
        sites = [i for i in range(n) if x>>i & 1]
        for k,i in enumerate(sites):
            E[j,i*L+allocated[i]] = 1
            if b == 1:
                H[j,i*L+1] = 1
            else:
                H[j,i*L+allocated[i]] = 1 if k else P+1-b
            allocated[i] += 1
    assert extension(sizes,E,H,target) == target


def all_graphs():
    # All allowed graphs of uniform pairs on five sites, all singles uniform.
    pairs = masks(5,2)
    for chosen in range(1 << len(pairs)):
        rows = [v for i,v in enumerate(pairs) if (chosen >> i) & 1]
        sizes = [2*max(1,len(rows))]*5
        h = matrices(sizes,rows) if chosen in (0,1,13,727,1023) else formula(sizes,rows)
        assert {t for t,z in enumerate(h) if z == 0} == {
            t for t in range(32) if t.bit_count() <= 2 and t not in rows}
    print('All 1024 graphs of uniform pairs with five uniform singles.')


def halves():
    # Four equal weights. Exhaust the decisions on the singles and the
    # three complementary pairs, including all nonuniform singleton cases.
    checked = 0
    for mask in range(128):
        good = {0}
        for i in range(4):
            if (mask >> i) & 1:
                good.add(1 << i)
        for j,s in enumerate((3,5,9)):
            if (mask >> (4+j)) & 1:
                good.update((s,s ^ 15))
        if any(x & y == y and y not in good for x in good for y in range(16)):
            continue
        rows = [x for x in range(1,16) if x.bit_count() <= 2 and x not in good
                and all(x ^ (1 << i) in good for i in range(4) if (x >> i) & 1)]
        for x in (3,5,9):
            delta = count(rows,x)-count(rows,x ^ 15)
            rows.extend([x if delta < 0 else x ^ 15]*abs(delta))
        assert all(count(rows,x) == count(rows,x ^ 15) for x in (3,5,9))
        h = matrices([2*max(1,len(rows))]*4,rows)
        assert {i for i,x in enumerate(h) if not x} == good
        checked += 1
    assert checked == 23
    print(f'Linear witnesses for all {checked} uniformity patterns on four sites.')


def fano():
    # The lines are lost, all other triples fail. The reference is site 8.
    lines = [t for t in masks(7,3) if sum_xor(t) == 0]
    assert len(lines) == 7 and all((x & y).bit_count() == 1 for x,y in combinations(lines,2))
    incidence(7,3,lines,True)
    print('Seven sites. One 13-dimensional code and its dual realize the Fano gain of 2/3.')


def sum_xor(mask):
    out = 0
    for i in range(7):
        if (mask >> i) & 1:
            out ^= (i+1)
    return out


if __name__ == '__main__':
    halves()
    all_graphs()
    all_ideals()
    for n,b in ((3,1),(4,1),(5,2)):
        codes(n,b)
    fano()
