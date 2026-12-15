"""Exact reference for chronological counts. The fast backend pads to integer Strassen."""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
from fractions import Fraction as F
import fast

def masked(X,Y,Q,D=2):
    left=Counter(u for u,v in Q); right=Counter(v for u,v in Q)
    ans={q:0 for q in Q}; high=set()
    for u,v in Q:
        a,b=X.get(u,{}),Y.get(v,{})
        if left[u]>D and right[v]>D:
            high.add((u,v))
        else:
            if left[u]>D or right[v]<=D and len(a)>len(b): a,b=b,a
            ans[u,v]=sum(x*b.get(w,0) for w,x in a.items())
    U=sorted({u for u,v in high}); V=sorted({v for u,v in high})
    li=defaultdict(dict); ri=defaultdict(dict)
    for u in U:
        for w,x in X.get(u,{}).items(): li[w][u]=x
    for v in V:
        for w,y in Y.get(v,{}).items(): ri[w][v]=y
    K=[]
    for w in li.keys()&ri.keys():
        a,b=li[w],ri[w]
        if len(a)+len(b)>D:
            K.append(w)
        else:
            for (u,x),(v,y) in product(a.items(),b.items()):
                if (u,v) in high:ans[u,v]+=x*y
    if K:
        M=fast.multiply([[li[w].get(u,0) for w in K] for u in U],
                        [[ri[w].get(v,0) for v in V] for w in K])
        for i,u in enumerate(U):
            for j,v in enumerate(V):
                if (u,v) in high:ans[u,v]+=M[i][j]
    return ans

def dyadic(i):
    z=0
    for k in reversed(range(i.bit_length())):
        if i>>k&1:
            B=1<<k
            yield z,B
            z+=B
    assert z==i

def aggregate(X,row,w,x): 
    X[row][w]=X[row].get(w,0)+x

def lifted(A,updates,D=2,base=True):
    t=len(updates); X=defaultdict(dict)
    if base:
        for (u,v),x in A.items():
            aggregate(X,(u,-1,1),v,x); aggregate(X,(v,-1,1),u,x)
    for i,(u,v,x) in enumerate(updates):
        for k in range(t.bit_length()):
            B=1<<k; I=i-i%B
            aggregate(X,(u,I,B),v,x); aggregate(X,(v,I,B),u,x)
    plan=[]
    for i,(u,v,x) in enumerate(updates):
        terms=list(dyadic(i))+([(-1,1)] if base else [])
        plan.append([((u,I,B),(v,J,C)) for (I,B),(J,C) in product(terms,repeat=2)])
    Q={q for row in plan for q in row}
    res=masked(X,X,Q,D)
    return [x*sum(res[q] for q in terms) for (_,_,x),terms in zip(updates,plan)]

def local_mixed(A,updates,bound,D=2):
    # Whole-batch time-tag columns are used by the transposed old-only linear computation.
    Adj=defaultdict(dict)
    for (u,v),x in A.items(): Adj[u][v]=Adj[v][u]=x
    H=defaultdict(list); prefixes=[]
    for u,v,d in updates:
        prefixes.append((len(H[u]),len(H[v])))
        H[u].append((v,d)); H[v].append((u,d))
    Y=defaultdict(dict)
    for v,L in H.items():
        for j,(u,d) in enumerate(L):
            aggregate(Y,(v,-1,1),u,d)
            for k in range(len(L).bit_length()):
                B=1<<k
                if B>=bound:aggregate(Y,(v,j-j%B,B),u,d)
    # Explicit structural output, independent of cancellation: it includes stored zeros.
    S={(u,c) for c,L in Y.items() for w in L for u in Adj[w]}
    V={(u,c):sum(Adj[u].get(w,0)*d for w,d in Y[c].items()) for u,c in S}
    # Reverse the explicit structural linear scalar for whole-batch columns.
    # The theorem uses the same transpose principle with the arithmetic fast backend.
    reverse=defaultdict(dict)
    for u,c in S:
        v,I,B=c
        if I==-1 and v in Adj[u]:
            for w,x in Adj[u].items():
                if w in Y[c]:reverse[v][w]=reverse[v].get(w,0)+F(x*Adj[u][v],2)
    mixed=[]
    for (u,v,d),(i,j) in zip(updates,prefixes):
        z=reverse[u].get(v,0)+reverse[v].get(u,0)
        for a,b,J in [(u,v,j),(v,u,i)]:
            for I,B in dyadic(J):
                if B>=bound:z+=V.get((a,(b,I,B)),0)
                else:z+=sum(Adj[a].get(w,0)*c for w,c in H[b][I:I+B])
        mixed.append(d*z)
    only=lifted({},updates,D,base=False)
    return [x+y for x,y in zip(mixed,only)]

def brute(A,updates):
    V=sorted({x for e in A for x in e}|{x for u,v,d in updates for x in (u,v)})
    W=dict(A)
    def count():
        return sum(W.get((a,b),0)*W.get((a,c),0)*W.get((b,c),0) for a,b,c in combinations(V,3))
    old=count(); ans=[]
    for u,v,d in updates:
        W[u,v]=W.get((u,v),0)+d
        new=count(); ans.append(new-old);old=new
    return ans

if __name__=='__main__':
    pairs=list(combinations(range(4),2)); masks=list(product((0,1),repeat=6))
    k=0
    for A,B in product(masks,repeat=2):
        W={e:a for e,a in zip(pairs,A) if a}; U=[(*e,b-a) for e,a,b in zip(pairs,A,B) if a!=b]
        want=brute(W,U)
        assert lifted(W,U,2)==local_mixed(W,U,2,2)==want;k+=1
    rng=Random(571392); nr=0
    for r in range(1000):
        n=rng.randrange(3,11); E=list(combinations(range(n),2))
        W={e:rng.randrange(-3,4) for e in E if rng.randrange(2)}
        U=[(*rng.choice(E),rng.randrange(-3,4)) for _ in range(rng.randrange(1,25))]
        if r%17==0:
            f=lambda v:v*10**20+10**30
            W={(f(a),f(b)):x for (a,b),x in W.items()}
            U=[(f(a),f(b),x) for a,b,x in U]
        if r%11==0:
            W={e:F(x,3) for e,x in W.items()};U=[(a,b,F(x,7)) for a,b,x in U]
        want=brute(W,U)
        assert lifted(W,U,3)==local_mixed(W,U,4,3)==want;nr+=1
    X={u:{w:(u+w)%6-2 for w in range(20)} for u in range(5)}
    Y={v:{w:(2*v+w)%7-3 for w in range(20)} for v in range(4)}
    q=set(product(X,Y))
    assert masked(X,Y,q,1)=={(u,v):sum(X[u][w]*Y[v][w] for w in range(20)) for u,v in q}
    print(k,'exhaustive distinct-edge sequences;',nr,'signed repeated-edge sequences; forced 5×20×4 exact mask;',fast.CALLS,'Strassen recursive calls')
