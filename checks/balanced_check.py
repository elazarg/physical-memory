"""Exact ranks of selected maximal cuts in MARGINALS.md.

Use a Vandermonde block for each finite difference. The two
off-diagonal blocks meet the pivot site only. Compute the ranks
of all restrictions directly after building the full matrix.
"""
from itertools import combinations
from math import comb
import numpy as np

from marginals_check import P, echelon


def subsets(items, k):
    return [frozenset(x) for x in combinations(items,k)]


def masks_from_pairs(targets):
    left,right = set(),set()
    for a,b in targets:
        for items,store in ((a,left),(b,right)):
            for i in range(len(items)+1):
                store.update(subsets(items,i))
    return sorted(left, key=sorted),sorted(right, key=sorted)


def evaluate(s, layers):
    g = np.zeros((s*len(layers), 2*s*len(layers)), dtype=np.int64)
    for index,layer in enumerate(layers):
        for j in range(2*s):
            z = 1+2*j+int(j in layer)
            g[s*index:s*index+s,j*len(layers)+index] = [pow(z,l,P) for l in range(s)]
    return g


def factors(indices):
    first,second = 1,1
    for j in indices:
        a,b = 2*j+1,2*j+2
        f = a*pow(a-1,-1,P) % P
        g = b*pow(b-1,-1,P) % P
        first = first*f % P
        second = second*(g*pow(f,-1,P)-1) % P
    return first,second


def difference(layers,t):
    return np.array([(-1)**(len(t)-len(p)) if p <= t else 0 for p in layers],dtype=np.int64)


def matrix(s, targets, fixed):
    # The pivot is zero. Any fixed remaining reference positions
    # have the same point in every layer.
    left,right = masks_from_pairs(targets)
    l,r = len(left),len(right)
    m = np.zeros((r,l), dtype=np.int64)
    for a,b in targets:
        assert not a & b and len(a | b | fixed) == s-1 and 0 not in a | b
        f,_ = factors(a | b | fixed)
        _,g = factors(a | b)
        c = pow(f*f*g,-1,P)
        m += c * np.outer(difference(right,b),difference(left,a))
        m %= P
    overall = np.zeros((s*(l+r),2*s*(l+r)),dtype=np.int64)
    ix = np.arange(2*s*(l+r)) % (l+r) < l
    overall[:s*l,ix] = evaluate(s,left)
    overall[s*l:,~ix] = evaluate(s,right)
    overall[:s*l:s,l:l+r] = 1
    overall[s*l::s,:l] = m
    return overall,l+r


def verify(s, targets, fixed=frozenset(), all_smaller=True):
    G,w = matrix(s,targets,fixed)
    sites = range(2*s)
    side = np.arange(G.shape[1]) // w
    lost = {a | b | fixed | {0} for a,b in targets}
    assert len(lost) == len(targets)
    for size in ([s-1,s] if all_smaller else [s]):
        for part in subsets(sites,size):
            a = np.isin(side,list(part))
            k = len(echelon(G[:,a])[1])
            assert k == w*size-int(part in lost), (part,k,lost)
    assert len(echelon(G)[1]) == s*w
    return w


def profile(s, chosen):
    targets = []
    a = frozenset(range(1,s))
    for j,t in enumerate(subsets(range(1,2*s),s-1)):
        if chosen >> j & 1:
            targets.append((t&a,t-a))
    return verify(s,targets)


def sparse(n,b,chosen):
    # All b-sets are encoded by splitting physical positions with a
    # moving half-window. Use one pivot inside the reference.
    s = n-b
    targets = []
    fixed = frozenset(range(n+1,2*s))
    for j,t in enumerate(subsets(range(1,n+1),b)):
        if chosen >> j & 1:
            for start in range(n):
                part = {1+(start+i)%n for i in range(n//2)}
                if len(t & part) == b//2:
                    targets.append((t & part,t-part))
                    break
            else:
                raise AssertionError(t)
    return verify(s, targets, fixed=fixed, all_smaller=False)


def windows():
    for n in range(3,80):
        for b in range(1,(n+1)//2):
            # The average left count lies within one of the target.
            t = b//2
            assert t-1 < b*(n//2)/n < t+1
            A,B = comb(n//2,t),comb(n-n//2,b-t)
            assert max(A,B) <= n*min(A,B)
            assert A*B <= comb(n,b)


if __name__ == '__main__':
    windows()
    for selection in range(1,8):
        profile(2,selection)
    widths = [profile(3,x) for x in (1,17,269,461,727,1023)]
    print('Direct ranks for seven selections on four sites and six on six sites.', widths)
    print('Two erasure families:', sparse(5,2,329),sparse(7,3,513))
