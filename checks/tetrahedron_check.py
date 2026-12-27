"""Fourteen events on the round sphere, ordered like the subsets of four elements ([COMPACT](../notes/COMPACT.md))."""
from itertools import combinations
from math import acos,pi,sqrt
v=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def n(p):
    r=sqrt(sum(a*a for a in p)); return tuple(a/r for a in p)
def d(p,q): return acos(max(-1,min(1,sum(a*b for a,b in zip(p,q)))))
S=[frozenset(c) for k in (1,2,3) for c in combinations(range(4),k)]
pos={s:n(tuple(sum(v[i][j] for i in s) for j in range(3))) for s in S}
T=1.2; t={s:T*(len(s)-1) for s in S}
m=9
for a in S:
    for b in S:
        if a==b: continue
        dt=t[b]-t[a]; D=d(pos[a],pos[b])
        if a<b: assert dt>D; m=min(m,dt-D)
        elif not b<a: assert abs(dt)<D,(a,b); m=min(m,D-abs(dt))
print('order of the 14 events is inclusion; least margin',m)
# run the 38 operation program, all bodies at rest
e=.01; ok=True; ops=0
land={i:0. for i in range(4)}; ops+=4
Y={}
for p in combinations(range(4),2):
    P=frozenset(p)
    for i in p: ok&= land[i]+d(pos[frozenset([i])],pos[P])<=T-2*e; ops+=1
    Y[P]=T; ops+=1
for l in range(4):
    C=frozenset(range(4))-{l}
    for P in Y:
        if P<C: ok&= Y[P]+d(pos[P],pos[C])<=2*T-5*e; ops+=1
    ok&= d(pos[frozenset([l])],pos[C])>2*T; ops+=1
print('program possible on the sphere',ok,'operations',ops)
