"""How often must one register be read?  Registers are written once, with 1.  See notes/RECALL.md.

N: two bodies at rest at distance one.  D: two lines, no signal between them.  T: three bodies pairwise at distance one.
Placements are enumerated, and timing is decided exactly by longest paths over difference constraints."""
import itertools as it, random
INF=10**9
def feasible(n,cons):   # x_b - x_a >= w (+ strict eps): cycles of weight>0 or strict zero -> infeasible
    K=1000
    d=[[-INF]*n for _ in range(n)]
    for a,b,w,strict in cons: d[a][b]=max(d[a][b],w*K+(1 if strict else 0))
    for k in range(n):
        for i in range(n):
            if d[i][k]>-INF:
                for j in range(n):
                    if d[k][j]>-INF: d[i][j]=max(d[i][j],d[i][k]+d[k][j])
    return all(d[i][i]<=0 for i in range(n))
def outcomes(prog,dist,L):
    ops=[(i,j,o) for i,t in enumerate(prog) for j,o in enumerate(t)]; ix={(i,j):k for k,(i,j,_) in enumerate(ops)}
    bits=sorted({o[1] for _,_,o in ops}); w={o[1]:(i,j) for i,j,o in ops if o[0]=='W'}
    reads=[(i,j,o[1]) for i,j,o in ops if o[0]=='R']; res=set()
    po=[(ix[i,j],ix[i,j+1],0,True) for i,t in enumerate(prog) for j in range(len(t)-1)]
    for pt in it.product(range(L),repeat=len(prog)):
        if pt and pt[0]!=0: continue            # symmetric worlds
        for pb in it.product(range(L),repeat=len(bits)):
            place=dict(zip(bits,pb))
            for vals in it.product((0,1),repeat=len(reads)):
                if vals in res: continue
                cons=list(po); ok=True
                for (i,j,x),v in zip(reads,vals):
                    if x not in w: ok&=(v==0); continue
                    wi,wj=w[x]
                    if wi==i and wj<j: ok&=(v==1); continue
                    D=dist(pt[wi],place[x])+dist(place[x],pt[i])
                    if v: 
                        if D>=INF: ok=False
                        else: cons.append((ix[wi,wj],ix[i,j],D,False))
                    elif D<INF: cons.append((ix[i,j],ix[wi,wj],-D,True))
                    if not ok: break
                if ok and feasible(len(ops),cons): res.add(vals)
    return res
near=lambda a,b:0 if a==b else 1
never=lambda a,b:0 if a==b else INF
def crit(prog):
    ops=[(i,j) for i,t in enumerate(prog) for j in range(len(t))]; w={o[1]:(i,j) for i,t in enumerate(prog) for j,o in enumerate(t) if o[0]=='W'}
    reads=[(i,j,o[1]) for i,t in enumerate(prog) for j,o in enumerate(t) if o[0]=='R']; res=set()
    for vals in it.product((0,1),repeat=len(reads)):
        E=[((i,j),(i,j+1)) for i,t in enumerate(prog) for j in range(len(t)-1)]; ok=True
        for (i,j,x),v in zip(reads,vals):
            if v==1:
                if x not in w: ok=False
                else: E.append((w[x],(i,j)))
            elif x in w and w[x][0]==i and w[x][1]<j: ok=False
        left=set(ops)
        while ok and left:
            free=[o for o in left if not any(b==o and a in left for a,b in E)]
            if not free: ok=False
            left-=set(free)
        if ok: res.add(vals)
    return res
def programs(ops,maxt):
    seen=set()
    for perm in set(it.permutations(ops)):
        n=len(perm)
        for cuts in range(maxt):
            for c in it.combinations(range(1,n),cuts):
                p=tuple(sorted(perm[a:b] for a,b in zip((0,)+c,c+(n,))))
                if p not in seen: seen.add(p); yield p
W=lambda x:('W',x);R=lambda x:('R',x)
n=0
for ops in ([W(0),R(0)],[W(0),R(0),W(1),R(1)]):
    for p in programs(ops,4):
        a=outcomes(p,near,2); assert a==outcomes(p,never,2)==outcomes(p,near,3)==crit(p),p; n+=1
random.seed(3); P=list(programs([W(0),R(0),W(1),R(1),W(2),R(2)],3)); 
for p in random.sample(P,150): assert outcomes(p,near,2)==outcomes(p,never,2)==crit(p),p; n+=1
print('one read per bit: same outcomes in all worlds and equal to the criterion,',n,'programs')
# all single-write programs with at most 4 operations: no separation; find separators with 5
def sep(k):
    out=[]
    kinds=set()
    for nb in range(1,k+1):
        for rd in it.product(range(0,k+1),repeat=nb):
            if sum(rd)+nb==k and tuple(sorted(rd))==rd: kinds.add(rd)
    for rd in kinds:
        ops=[W(i) for i in range(len(rd))]+[R(i) for i,r in enumerate(rd) for _ in range(r)]
        if max(rd)<2: continue
        for p in programs(ops,4):
            a,b=outcomes(p,near,2),outcomes(p,never,2)
            if a!=b: out.append((p,a-b,b-a))
    return out
for k in (3,4,5):
    s=sep(k); print(k,'operations, programs that separate N and D:',len(s))
    assert (len(s)>0)==(k==5) and all(not c for _,_,c in s)
    for x in s: print('  ',x)
P=((W(0),W(1)),(R(1),R(0),R(0)))
assert outcomes(P,near,2)-outcomes(P,never,2)=={(1,0,1)}
print('ok')
