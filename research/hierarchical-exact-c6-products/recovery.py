from fractions import Fraction
from itertools import combinations, product
from random import Random

def inv(M):
    n=len(M)
    T=[[Fraction(v) for v in row]+[Fraction(i==j) for j in range(n)] for i,row in enumerate(M)]
    for c in range(n):
        p=next(p for p in range(c,n) if T[p][c])
        T[c],T[p]=T[p],T[c]
        T[c]=[x/T[c][c] for x in T[c]]
        for j in range(n):
            if j!=c:
                a=T[j][c];T[j]=[x-a*y for x,y in zip(T[j],T[c])]
    return [row[n:] for row in T]

def recover(rows,n):
    from math import lcm
    # Full histories included so this routine exercises old-row zero padding.
    U=[]; P=[]; A=[]; I=[]; G=[]
    for R in rows:
        r=len(U)
        a=[sum(int(p in R)*I[j][i] for j,p in enumerate(P)) for i in range(r)]
        by=[sum(v in R for v in u) for u in U]
        error=len(R)-2*sum(x*y for x,y in zip(a,by))+sum(a[i]*G[i][j]*a[j] for i in range(r) for j in range(r))
        assert error>=0
        if error:
            p=next(j for j in range(n) if sum(a[t] for t,u in enumerate(U) if j in u)!=int(j in R))
            assert p not in P
            P.append(p);U.append(R)
            I=inv([[int(p in u) for p in P] for u in U])
            G=[old+[z] for old,z in zip(G,by)]+[by+[len(R)]]
            a=[0]*r+[1]
        A.append(a)
    # lcm of the inverse entries suffices and divides the pivot determinant.
    D=lcm(*(v.denominator for row in I for v in row))
    A=[tuple(int(x*D) for x in a)+(0,)*(len(U)-len(a)) for a in A]
    V=[tuple(int(j in u) for u in U) for j in range(n)]
    assert all(sum(x*y for x,y in zip(a,v))==D*int(j in rows[i])
               for i,a in enumerate(A) for j,v in enumerate(V))
    return D,A,V

class Node:
    def __init__(self,G,ids):
        self.ids=ids; self.kids=None
        if len(ids)<=1:return
        n=len(ids)//2;l=ids[:n];r=ids[n:]; rev={v:i for i,v in enumerate(r)}
        self.kids=(Node(G,l),Node(G,r))
        self.D,self.A,self.V=recover([{rev[v] for v in G[u] if v in rev} for u in l],len(r))

def signed_injections(N,H,initial=None):
    from functools import cache
    h=len(H)
    if initial is None:initial=tuple(tuple(1 for _ in N.ids) for _ in H)
    @cache
    def go(N,I,W):
        if not I:return 1
        if len(I)>len(N.ids) or any(not any(w) for w in W):return 0
        if N.kids is None:return W[0][0]
        L,R=N.kids; n=len(L.ids)
        ans=0
        for M in range(1<<len(I)):
            a=tuple(i for i in range(len(I)) if M>>i&1);b=tuple(i for i in range(len(I)) if not M>>i&1)
            if len(a)>len(L.ids) or len(b)>len(R.ids):continue
            A0={i:W[i][:n] for i in a}; B0={j:W[j][n:] for j in b}
            if not all(map(any,A0.values())) or not all(map(any,B0.values())):continue
            C=[(i,j) for i in a for j in b if I[j] in H[I[i]]]
            num=0
            for labels in product(range(len(N.A[0])),repeat=len(C)):
                A=A0.copy();B=B0.copy()
                for (i,j),t in zip(C,labels):
                    A[i]=tuple(x*w[t] for x,w in zip(A[i],N.A))
                    B[j]=tuple(x*w[t] for x,w in zip(B[j],N.V))
                x=go(L,tuple(I[i] for i in a),tuple(A[i] for i in a))
                if x:num+=x*go(R,tuple(I[j] for j in b),tuple(B[j] for j in b))
            q,r=divmod(num,N.D**len(C))
            assert not r
            ans+=q
        return ans
    return go(N,tuple(range(h)),initial)

def graph(n,edges):
    g=[set() for _ in range(n)]
    for x,y in edges:g[x].add(y);g[y].add(x)
    return g

def brute(G,H,W):
    def run(A,val):
        i=len(A)
        if i==len(H):return val
        return sum(run(A+(j,),val*w) for j,w in enumerate(W[i]) if w and j not in A and
                   all(A[k] in G[j] for k in H[i] if k<i))
    return run((),1)

if __name__=='__main__':
    rng=Random(30616)
    cycle=graph(6,((i,(i+1)%6) for i in range(6)))
    nontrivial=negative=0
    for _ in range(150):
        n=rng.randrange(2,9)
        G=graph(n,(xy for xy in combinations(range(n),2) if rng.randrange(2)))
        N=Node(G,tuple(range(n)))
        nontrivial+=N.D>1
        negative+=any(x<0 for a in N.A for x in a)
        w=tuple((1,)*n for _ in cycle)
        c=signed_injections(N,cycle,w);assert c==brute(G,cycle,w) and c%12==0
        k=rng.randrange(1,7)
        H=graph(k,(xy for xy in combinations(range(k),2) if rng.randrange(2)))
        W=tuple(tuple(rng.randrange(-2,3) for _ in range(n)) for _ in range(k))
        assert signed_injections(N,H,W)==brute(G,H,W)
    # A genuine rank-three factor with denominator two, not just duplicate rows.
    found=False
    for c in combinations(range(1,16),3):
        rows=[{j for j in range(4) if x>>j&1} for x in c]
        for x in range(1,16):
            Q=rows+[{j for j in range(4) if x>>j&1}]
            D,A,V=recover(Q,4)
            if D>1 and any(v<0 for a in A for v in a):
                found=True;break
        if found:break
    assert found
    G=graph(8,[(i,j+4) for i,r in enumerate(Q) for j in r]+[(i,i+1) for i in range(0,8,2)])
    N=Node(G,tuple(range(8)));assert N.D==D
    W=tuple(tuple(rng.randrange(-2,3) for _ in range(8)) for _ in cycle)
    assert signed_injections(N,cycle,W)==brute(G,cycle,W)
    print("PASS 150 true C6 and 150 signed injection controls; exact signed denominator",D)
    # Dense cut: every row and every column distinct, rank less than size.
    k=4;s=1<<k;q=s-k
    Q=[(set(range(q))|{q+j for j in range(k) if i>>j&1}) if i<q else
       {j for j in range(q) if j>>(i-q)&1} for i in range(s)]
    DT,AT,VT=recover(Q,s)
    assert len({frozenset(v) for v in Q})==s
    assert len({tuple(j in R for R in Q) for j in range(s)})==s
    assert len(AT[0])<=2*k+1<s
    print("PASS dense strict distinct-type fixture: occupied",s,"/",s,"rational rank",len(AT[0]))
