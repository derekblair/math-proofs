from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from lift import lifted,masked
from fast import multiply

def normal(A,n,changes):
    # Optional normalized replace/delete view; additive input is independent.
    S=dict(A); out=[]
    for u,v,w in changes:
        k=tuple(sorted((u,v)))
        if u==v:raise ValueError("loop")
        out.append((*k,w-S.get(k,0)))
        if w:S[k]=w
        else:S.pop(k,None)
    return out

def chunked(n,A,updates,b,s,threshold=2):
    state=[[0]*n for _ in range(n)]
    for (u,v),x in A.items():state[u][v]=state[v][u]=x
    out=[]; audit=Counter()
    for l in range(0,len(updates),b):
        E=updates[l:l+b]; U=lifted({},E,threshold,base=False)
        # Build local incident ranks BEFORE their respective global edit.
        h=[[] for _ in range(n)]; pos=[]
        for u,v,d in E:
            pos.append((len(h[u]),len(h[v])))
            h[u].append((v,d));h[v].append((u,d))
        rows=[]; bank={}
        for v,L in enumerate(h):
            if not L: continue
            buf=[0]*n
            for j,(w,d) in enumerate(L):
                if j and j%s==0:
                    bank[v,j]=len(rows);rows.append(buf.copy())
                buf[w]+=d
        audit['chunks']+=1; audit['rows']+=len(rows)
        assert len(rows)<=2*len(E)//s
        old=multiply(state,state)
        bulk=multiply(rows,state) if rows else []
        def mixed(v,q,k):
            j=k-k%s
            a=0 if j==0 else bulk[bank[v,j]][q]
            tail=h[v][j:k]
            assert len(tail)<s
            audit['tail terms']+=len(tail)
            return a+sum(d*state[u][q] for u,d in tail)
        for (u,v,d),(i,j),z in zip(E,pos,U):
            out.append(z+d*(old[u][v]+mixed(u,v,i)+mixed(v,u,j)))
        for u,v,d in E:
            state[u][v]+=d;state[v][u]+=d
    return out,audit

def brute(n,A,updates):
    W=dict(A)
    triples=list(combinations(range(n),3))
    def score():
        return sum(W.get((u,v),0)*W.get((v,w),0)*W.get((u,w),0)for u,v,w in triples)
    out=[]; old=score()
    for u,v,x in updates:
        W[u,v]=W.get((u,v),0)+x
        new=score();out.append(new-old);old=new
    return out

def verify():
    n=3;pairs=list(combinations(range(n),2)); enum=0
    for a in product([-1,0,2],repeat=3):
        A=dict(zip(pairs,a))
        for xs in product(range(3),repeat=4):
            h=[(*pairs[i],d)for i,d in zip(xs,[1,-2,3,-3])]
            v,ev=chunked(n,A,h,1+enum%5,1+(enum//5)%4,1+enum%3)
            assert v==brute(n,A,h)
            assert v==lifted(A,h,12,base=True)
            enum+=1
    rng=Random(0x488A)
    random_cases=240
    for i in range(random_cases):
        n=rng.randrange(3,10); pairs=list(combinations(range(n),2))
        def x(): return F(rng.randrange(-7,8),rng.randrange(1,7))
        A={e:x() for e in pairs if rng.randrange(3)}
        h=[(*rng.choice(pairs),x())for _ in range(rng.randrange(48))]
        if i&1:h=normal(A,n,h)
        q,a=chunked(n,A,h,1+rng.randrange(13),1+rng.randrange(7),5+rng.randrange(4))
        assert q==brute(n,A,h)==lifted(A,h,12,base=True)
    n=11; A={(u,v):F(u-2*v,7)for u,v in combinations(range(n),2)}
    pairs=list(combinations(range(n),2))
    # Hostile chronology: dense graph touches all pairs, alternates signs,
    # and repeatedly crosses a chunk boundary with the same pair.
    h=[(*pairs[(13*j+7)%55],F((-1)**j*(j%9),3)) for j in range(119)]
    h[20]=h[19];h[40]=(*h[39][:2],-h[39][2])
    v,a=chunked(n,A,h,20,3,10)
    assert v==brute(n,A,h)==lifted(A,h,12,base=True)
    assert a['chunks']==6 and a['rows']>0 and a['tail terms']>0
    X={u:{w:u-w for w in range(6)} for u in range(3)}
    Y={v:{w:v+w for w in range(6)} for v in range(4)}
    marks=set(product(X,Y))
    vals=masked(X,Y,marks,2)
    assert vals=={(u,v):sum((u-w)*(v+w) for w in range(6))for u,v in marks}
    print('PASS',enum,'exhaustive histories',random_cases,'signed rational histories',
          'dense hostile chronology',sorted(a.items()))
if __name__=='__main__':verify()
