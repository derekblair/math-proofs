from itertools import combinations

def e(x,y):return tuple(sorted((x,y)))
def path(P):return {e(x,y) for x,y in zip(P,P[1:])}
def cycl(P):return path(P+[P[0]])
def hamilton(N,G):
    adj=[[] for _ in range(N)]
    for a,b in G:adj[a].append(b);adj[b].append(a)
    def go(seq,seen):
        if len(seq)==N:
            if seq[0] in adj[seq[-1]] and seq[1]<seq[-1]:yield seq
        else:
            for y in adj[seq[-1]]:
                if not (seen>>y)&1:yield from go(seq+[y],seen|(1<<y))
    yield from go([0],1)

def mate(m):
    P=[x for i in range(m) for x in (i,m+(2*i)%m)]
    B=[2*m]+P[:2]+[2*m+1]+P[2:4]+[2*m+2]+P[4:]
    M={e(i,m+(2*i)%m) for i in range(m)}
    return B,M
checks=0
for m in range(7,152,2):
    G,M=mate(m)
    B=cycl(G)
    V=list(range(2*m)); R=path(V)
    assert M<=B and not R&B and len({x for p in M for x in p})==2*m
    for i,j in combinations(range(2*m-1),2):
        if i+1<j: assert not (e(i,j) in B and e(i+1,j+1) in B)
    # Direct path witnesses at small sizes, independent of parity.
    if m<=11:
        close=e(0,2*m-1)
        hs=[cycl(W) for W in hamilton(2*m,R|M|{close}) if close in cycl(W)]
        assert R|{close} in hs and len(hs)>=2
    checks+=1

U=cycl([0,1,2]);V=cycl([3,4,5]);rungs={e(0,3),e(1,4),e(2,5)}
P=U|V|rungs
H=[cycl(W) for W in hamilton(6,P)]
assert len(H)==3
for a,b in combinations(rungs,2):
    assert sum({a,b}<=C for C in H)==1
print(checks,"unbounded-shore finite prefixes checked; triangular-prism obstruction exact")

word=[0,1,0,2,3,1,3,0,3,2,1,2]
alt=[0,7,8,6,5,4,3,2,1,10,9,11]
v=0
pref=[0]
for x in word:
    v^=1<<x;pref.append(v)
assert pref==[0,1,3,2,6,14,12,4,5,13,9,11,15]
assert len(set(pref))==len(pref)
for m in range(2,31):
    n=12*m
    R=cycl(list(range(n)))
    G={e(12*b+i,12*b+j) for b in range(m)
       for i,j in combinations(range(12),2) if word[i]==word[j]}
    assert len(G)==n and not R&G
    for i in range(n):
        t=0
        for k in range(1,n+1):
            j=(i+k-1)%n;t^=1<<(4*(j//12)+word[j%12])
            assert t
    H=cycl([12*b+i for b in range(m) for i in alt])
    assert H and H!=R and H<=R|G

R=cycl([0,2,5,7,1,6,3,8,4,9]); G=cycl([0,1,2,3,4])|cycl([5,6,7,8,9])
assert not R&G
cut={e(x,y) for x,y in R if (x<5)!=(y<5)}
hist={}
hs=[cycl(W) for W in hamilton(10,R|G)]
for H in hs: hist[len(H&cut)]=hist.get(len(H&cut),0)+1
assert len(cut)==8 and hist[8]==1 and len(hs)>1
for u,v in cut:
    keep={z for z in R if u in z or v in z}
    assert any(H!=R and keep<=H for H in hs)
print('29 no-matched-interval block-chain prefixes; exact 5+5 cut histogram',hist)

word=[0,1,0,2,1,3,2,0,2,3,1,3]
alt=[0,1,2,3,6,7,8,9,5,4,10,11]
from itertools import product
gadget_total=0
for m in range(2,31):
    n=12*m
    colors=[4*b+j for b in range(m) for j in word]
    for z in range(12,n,12):colors[z-1],colors[z]=colors[z],colors[z-1]
    R=cycl(list(range(n))); positions=[[i for i,v in enumerate(colors) if v==c] for c in range(4*m)]
    B={e(i,j) for pos in positions for i,j in combinations(pos,2)}
    assert len(B)==n and not R&B
    pref=[0]
    for c in colors:pref.append(pref[-1]^(1<<c))
    allmask=pref[-1]
    assert len(set(pref))==n+1
    S=set(pref)
    assert all(p^allmask not in S for p in pref[1:-1])
    # Enumerate all red intervals literally, test that none is matched or green closed.
    for i in range(n):
        subset=set(); p=0
        for k in range(n):
            j=(i+k)%n;subset.add(j);p^=1<<colors[j]
            assert p
            if k+1<n:
                assert any(c!=0 and c!=3 for pos in positions if (c:=sum(v in subset for v in pos)))
    if m<=7:
        hs=set()
        for mask in product((False,True),repeat=m):
            H=cycl([12*b+i for b,sw in enumerate(mask) for i in (alt if sw else range(12))])
            assert H<=R|B
            hs.add(frozenset(H))
        assert len(hs)==2**m
        gadget_total+=len(hs)
print('29 four-edge-connected obstruction prefixes and',gadget_total,'explicit distinct block-choice cycles checked')
