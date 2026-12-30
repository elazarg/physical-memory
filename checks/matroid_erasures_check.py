"""Small instances of MATROID-ERASURES.md.

Enumerate all labelled matroids through five elements. Compare the hull
answer with an independent exact test using only entropy inequalities.
Construct generator matrices over a prime field for selected instances.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations
from math import lcm
import numpy as np
import z3

from marginals_check import P, masks, extension


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def is_matroid(bases):
    # Basis exchange. All input families are nonempty and uniform.
    return all(any((a ^ x | y) in bases for y in bits(b & ~a))
               for a in bases for b in bases for x in bits(a & ~b))


def optimize(n, a, b, bases):
    """Enumerate all affordable points and all segment intersections."""
    assert 0 <= a < b and a+b < n
    s = n-a-b
    points = {}
    for H in range(1 << n):
        r = max((H & ~x).bit_count() for x in bases)
        t = H.bit_count()-2*r
        if t >= 0:
            points.setdefault((t,min(r,s)),(H,r))
    # Ignoring dominated points also avoids using an outside component
    # with a nonmaximal first coordinate when n < 2b.
    good = [(t,v,*data) for (t,v),data in points.items()
            if t == 0 and v == 0 or not any(
                i >= t and j <= v and (i,j) != (t,v) for i,j in points)]
    d = 2*(b-a)
    candidates = []
    for p in good:
        cost = 2*p[0]+p[1]
        if cost > d:
            continue
        candidates.append((F(p[0]),[(F(1),p)]))
        for u in good:
            cost2 = 2*u[0]+u[1]
            if cost < d < cost2:
                mix = F(d-cost,cost2-cost)
                candidates.append((p[0]*(1-mix)+u[0]*mix,[(1-mix,p),(mix,u)]))
    return max(candidates)


def supported(n,a,b,part):
    _,_,H,r = part
    components = [(H,r)]
    if r > n-a-b:
        components.append((((1 << n)-1) ^ H,n-b-r))
    return components


def construction(n,a,b,bases,actual=False):
    gain,mixture = optimize(n,a,b,bases)
    rate = n-2*b+gain
    if a == 0 and is_matroid(bases):
        assert rate == n-max((x|y).bit_count() for x in bases for y in bases)
    assert 0 <= rate <= n-a-b
    if not rate:
        return rate
    L = 2*lcm(*(p.denominator for p,part in mixture))
    R = 1 << n
    full = R-1
    sizes = [L]*n+[int(rate*L)]
    half = sum(sizes)//2
    assert half*2 == sum(sizes)
    copies = []
    for p,part in mixture:
        copies.extend([supported(n,a,b,part)]*int(p*L/2))
    assert len(copies)*2 == L
    components = [item for group in copies for item in group]
    e = [sum(max(0,(x & H).bit_count()-r) for H,r in components)
         for x in range(R)]
    target = []
    for x in range(2*R):
        t = x & full
        total = t.bit_count()*L+(sizes[-1] if x & R else 0)
        target.append(max(e[t],total-half+e[full ^ t]))
    assert target[R] == 0
    recover = {x for x in range(R) if target[x] == target[R|x]}
    assert bases | set(masks(n,a)) <= recover
    assert recover == {x for x in range(R) if
                       2*(e[x]-e[full ^ x]) >= L*(2*(x.bit_count()-b)+gain)}
    if actual:
        rows = e[full]
        E,H2 = np.zeros((2,rows,2*half), dtype=np.int64)
        pos = 0
        for c,group in enumerate(copies):
            for pool,r in group:
                for degree in range(pool.bit_count()-r):
                    for single in bits(pool):
                        j = single.bit_length()-1
                        E[pos,L*j+2*c] = H2[pos,L*j+2*c+1] = pow(j+1,degree,P)
                    pos += 1
        assert pos == rows
        assert extension(sizes,E,H2,target) == target
        print(f'Code for n={n}, a={a}, b={b}, {len(bases)} losses, '
              f'rate {rate}, {L} field elements/site, {half} generator rows.')
    return rate


def entropy(n,a,b,bases,rate,classes=()):
    # The variables are physical entropy deficits. Use only elementary
    # one-site inequalities, their duals, and the erasure equalities.
    s = z3.SolverFor('QF_LRA')
    full = (1 << n)-1
    # For larger symmetric examples take the group average.
    # All constraints are linear, and the measured rate is invariant.
    if classes:
        assert sum(x.bit_count() for x in classes) == n
        assert sum(classes) == full and all(not x & y for x,y in combinations(classes,2))
    def profile(x):
        if classes:
            return tuple((x & c).bit_count() for c in classes)
        return x
    patterns = {profile(x) for x in bases}
    assert bases == {x for x in range(full+1) if profile(x) in patterns}
    f = [z3.Real(f'f{profile(x)}') for x in range(full+1)]
    x = z3.Real('x')
    s.add(x > z3.Q(rate.numerator,rate.denominator),f[0] == 0)
    seen = set()
    for t in range(full+1):
        if profile(t) in seen:
            continue
        seen.add(profile(t))
        if t.bit_count() <= a or t in bases:
            s.add(f[t]-f[full ^ t] == x + (2*t.bit_count()-n))
        free = full ^ t
        for i in bits(free):
            s.add(f[t|i] >= f[t])
            s.add(f[t|i]-f[t]+f[free]-f[free ^ i] <= 2)
        for i,j in combinations(bits(free),2):
            s.add(f[t|i|j]+f[t] >= f[t|i]+f[t|j])
    assert s.check() == z3.unsat, (n,a,b,sorted(bases),rate)


def small():
    for n in range(1,6):
        perms = [[sum(1 << p[i] for i in range(n) if x >> i & 1)
                  for x in range(1 << n)] for p in permutations(range(n))]
        count = checked = 0
        seen = set()
        for b in range(n+1):
            sets = masks(n,b)
            for u in range(1,1 << len(sets)):
                family = {y for k,y in enumerate(sets) if u >> k & 1}
                if not is_matroid(family):
                    continue
                count += 1
                key = min(tuple(sorted(p[y] for y in family)) for p in perms)
                for a in range(min(b,n-b)):
                    rate = construction(n,a,b,family)
                    if (key,a) not in seen:
                        seen.add((key,a))
                        entropy(n,a,b,family,rate)
                        checked += 1
        assert count == [1,2,5,16,68,406][n]
        print(f'{count} labelled matroids on {n} sites. '
              f'{checked} entropy tests up to relabelling.')


def exact_profiles():
    # The common-site test also works when n=2b. Enumerate all nonempty
    # b-uniform families with nonempty common intersection through n=6.
    count = attained = 0
    for n in range(2,7):
        full = (1 << n)-1
        for b in range(1,1+n//2):
            allsets = set(masks(n,b))
            done = set()
            for site in bits(full):
                star = [x for x in allsets if x & site]
                for mask in range(1,1 << len(star)):
                    targets = frozenset(x for i,x in enumerate(star) if mask >> i & 1)
                    if targets in done:
                        continue
                    done.add(targets)
                    C = reduce(int.__and__,targets)
                    unlisted = {x for x in allsets-targets if x & C == C}
                    # Multiply every deficit by L/2. Use eta=1/4 for
                    # nonattainment and theta small enough in both cases.
                    p = 4*(1+len(unlisted))
                    k = p if C.bit_count() >= 2 or not unlisted else 3*p//4
                    e = [k*int(x & C == C) + sum((full ^ x) & t == full ^ x
                                                for t in unlisted)
                         for x in range(full+1)]
                    assert e[full] <= 2*b*p-k
                    recovered = {x for x in range(full+1) if
                                 e[x]-e[x ^ full] >= 2*p*(x.bit_count()-b)+k}
                    assert recovered == targets | {
                        x for x in range(full+1) if x.bit_count()<b}
                    count += 1
                    attained += int(k == p)
    print(f'{count} nonempty common-intersection families through six sites, '
          f'{attained} attaining the one-unit gain.')


if __name__ == '__main__':
    small()
    exact_profiles()
    # All pairs from one triangle on five sites.
    assert construction(5,1,2,{3,5,6},actual=True) == F(5,3)

    # Fractional mixtures, the outside component, and large b.
    for n,a,b,large,classes,expected in [
        (7,1,3,{7,11,13},(1,14,112),F(8,3)),
        (8,3,4,{x for x in masks(8,4) if (x & 31).bit_count() >= 3},
         (31,224),F(2,3)),
        (9,3,5,{x for x in masks(9,5) if (x & 63).bit_count() >= 4},
         (63,448),F(3,5))]:
        assert is_matroid(large)
        assert construction(n,a,b,large,actual=True) == expected
        entropy(n,a,b,large,expected,classes)

    # Fano. For a line use one column at each of its sites, shared by
    # the two orthogonal spaces. Every pair misses exactly two lines.
    lines = [x for x in masks(7,3)
             if not reduce(
                 int.__xor__,(i.bit_length() for i in bits(x)))]
    assert len(lines) == 7
    assert all(sum(not x & y for y in lines) == 2 for x in masks(7,2))
    nonconcurrent = 0
    for selection in range(1,128):
        lost = [x for i,x in enumerate(lines) if (selection >> i) & 1]
        if any(all(x & y for x in lost) for y in bits(127)):
            continue
        nonconcurrent += 1
        assert any(not a & b & c for a,b,c in combinations(lost,3))
        pos = [0]*7
        E,H = np.zeros((2,len(lost),26),dtype=np.int64)
        for j,x in enumerate(lost):
            for site,coef in zip(bits(x),(1,1,P-2),strict=True):
                i = site.bit_length()-1
                E[j,3*i+pos[i]] = 1
                H[j,3*i+pos[i]] = coef
                pos[i] += 1
        assert max(pos) <= 3
        def hits(t):
            return sum(x & t == x for x in lost)
        target = [max(hits(t),3*(t & 127).bit_count()+5*(t>>7)-13+hits(t ^ 255))
                  for t in range(256)]
        assert target[128] == 0
        assert {t for t in range(128) if target[t] == target[t|128]} == {
            t for t in range(128) if t.bit_count() <= 2 or t in lost}
        if selection in (7,15,31,63,127) or nonconcurrent == 1:
            assert extension([3]*7+[5],E,H,target) == target
    assert nonconcurrent == 92
    print(f'Fano incidence construction for {nonconcurrent} nonconcurrent subfamilies.')
