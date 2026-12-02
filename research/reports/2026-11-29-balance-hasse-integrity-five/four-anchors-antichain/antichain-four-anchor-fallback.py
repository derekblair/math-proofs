from collections import Counter
from pathlib import Path

def build(L,H):
    n=4
    E=[]
    for lo,hi in ((L,True),(H,False)):
        for s in range(1,16):
            if not lo>>(s-1)&1:continue
            for a in range(4):
                if s>>a&1:E.append((a,n) if hi else (n,a))
            n+=1
    # These are the generating relations, not necessarily covers.
    A=[0]*n
    for i,j in E:A[i]|=1<<j
    for k in range(n):
        for i in range(n):
            if A[i]>>k&1:A[i]|=A[k]
    assert all(not A[i]>>i&1 for i in range(n))
    return n,A

def bits(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1

def balance(n,A):
 V=(1<<n)-1;P=[sum(1<<i for i in range(n) if A[i]>>j&1) for j in range(n)]
 pairs=[(i,j) for i in range(n) for j in range(i+1,n) if not (A[i]>>j&1 or A[j]>>i&1)]
 if not pairs:return True
 pref={0:1};active=[0];arcs={}
 for _ in range(n):
  nxt={}
  for I in active:
   W=tuple(x for x in bits(V^I) if not P[x]&~I);arcs[I]=W
   for x in W:
    K=I|1<<x;nxt[K]=nxt.get(K,0)+pref[I]
  pref.update(nxt);active=list(nxt)
 suc={V:1}
 for I,W in reversed(arcs.items()):
  suc[I]=sum(suc[I|1<<x] for x in W)
 C=suc[0];assert C==pref[V]>0
 # Aggregate comparison counts along transitions adding i while j still absent.
 wins=[[0]*n for _ in range(n)]
 for I,W in arcs.items():
  for i in W:
   J=I|1<<i;q=pref[I]*suc[J]
   for j in bits(V^J):wins[i][j]+=q
 return next(((i,j,wins[i][j],C) for i,j in pairs if C<=3*wins[i][j]<=2*C),None)


if __name__=='__main__':
    done=Counter()
    path=Path('antichain-four-anchor-verified.log')
    rows=[l.split() for l in path.read_text().splitlines() if l.startswith('unresolved ')]
    assert len(rows)==250
    for _,L,H,sz in rows:
        n,A=build(int(L),int(H))
        assert n==int(sz[2:])
        res=balance(n,A)
        assert res is not None,(L,H,n)
        done[n]+=1
    print('exact fallback',sum(done.values()),sorted(done.items()))
