from fractions import Fraction as Q
from itertools import combinations

def digits(i,p,d):
    out=[]
    for _ in range(d):out.append(i%p);i//=p
    return out
def index(x,p):
    y=0
    for a in reversed(x):y=y*p+a
    return y

class Ring:
    def __init__(self,p,d):
        self.p=p;self.d=d;self.size=p**d
        self.zero=self.c(0);self.one=self.c(1)
        self.roots=[tuple(int(i==j) if j<p-1 else -1 for i in range(p-1))
                    for j in range(p)]
    def c(self,a):return (a,)+(0,)*(self.p-2)
    def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
    def scale(self,k,a):return tuple(k*x for x in a)
    def mul(self,a,b):
        q=[0]*self.p
        for i,x in enumerate(a):
            for j,y in enumerate(b):q[(i+j)%self.p]+=x*y
        return tuple(x-q[-1] for x in q[:-1])
    def dot(self,a,b):
        v=self.zero
        for x,y in zip(a,b):v=self.add(v,self.mul(x,y))
        return v
    def sum(self,terms):
        a=self.zero
        for z in terms:a=self.add(a,z)
        return a
    def shift(self,i,c):
        return index([(c*x)%self.p for x in digits(i,self.p,self.d)],self.p)
    def dft(self,X,sgn=1):
        p=self.p;z=list(X);s=1
        for _ in range(self.d):
            for i in range(0,self.size,p*s):
                for j in range(s):
                    t=[z[i+j+k*s] for k in range(p)]
                    for k in range(p):
                        z[i+j+k*s]=self.sum(self.mul(t[a],self.roots[(sgn*k*a)%p])
                                            for a in range(p))
            s*=p
        return z
    def conv(self,X,Y):
        Z=self.dft([self.mul(x,y) for x,y in zip(self.dft(X),self.dft(Y))],-1)
        assert all(not z%self.size for a in Z for z in a)
        return [tuple(z//self.size for z in a) for a in Z]

def factor(L,m,p,stats):
    n=len(L);basis=[];space=[];pivot=[]
    # space is in echelon form and retains an equivalent basis.
    # record row representatives and solve at their pivots exactly.
    while True:
        d=len(basis);K=Ring(p,d)
        V=[[int(c in L[i]) for i in basis] for c in range(m)]
        def solve(b):
            if not d:return []
            A=[[V[c][i] for i in range(d)]+[x] for c,x in zip(pivot,b)]
            for i in range(d):
                j=next(j for j in range(i,d) if A[j][i]);A[i],A[j]=A[j],A[i]
                inv=pow(A[i][i],-1,p)
                A[i]=[a*inv%p for a in A[i]]
                for j in range(d):
                    if j!=i:
                        y=A[j][i]
                        A[j]=[(a-y*b)%p for a,b in zip(A[j],A[i])]
            return [z[-1] for z in A]
        U=[solve([int(c in A) for c in pivot]) for A in L]
        b=[0]*K.size
        for v in V:b[index(v,p)]+=1
        H=K.dft(list(map(K.c,b)))
        stats['vertex factor certification rounds']+=1
        bad=None
        for i,(a,X) in enumerate(zip(U,L)):
            u=index(a,p)
            z=K.sum(H[K.shift(u,j)] for j in range(p));assert not any(z[1:]) and not z[0]%p
            if len(X)!=m-z[0]//p or any(sum(x*y for x,y in zip(a,V[c]))%p!=1 for c in X):
                bad=i;break
        if bad is None:return U,V,H,K
        stats['independent rows added']+=1
        w=[int(c in L[bad]) for c in range(m)]
        for v,c in zip(space,pivot):
            a=w[c]
            if a:w=[(x-a*y)%p for x,y in zip(w,v)]
        j=next(i for i,x in enumerate(w) if x)
        g=pow(w[j],-1,p);space.append([w_i*g%p for w_i in w])
        pivot.append(j);basis.append(bad)

def adjust(L,F):
    d={}
    for A in L:
        for j in A:d[j]=d.get(j,0)+1
    x=F-sum(len(A)**2 for A in L)-sum(w*(w-1) for w in d.values())
    assert x>=0 and not x%4
    return x//4

def finite_count(L,m,p,stats):
    U,V,H,K=factor(L,m,p,stats)
    a=[0]*K.size
    for u in U:a[index(u,p)]+=1
    a=list(map(K.c,a));abar=[a[K.shift(u,-1)] for u in range(K.size)]
    S=[K.add(K.c(m),K.scale(-1,z)) for z in H]
    S2=[K.mul(x,x) for x in S]
    D=K.add(K.scale(2*len(L),K.dot(a,S2)),K.scale(2,K.mul(K.dot(a,S),K.dot(a,S))))
    D=K.add(D,K.dot(K.conv(a,a),S2))
    D=K.add(D,K.scale(-4,K.dot([K.mul(x,y) for x,y in zip(a,S)],K.conv(abar,S))))
    q=K.add(K.roots[1],K.scale(-1,K.one))
    q=K.mul(q,q);q=K.mul(q,q)
    j=next(i for i,x in enumerate(q) if x)
    assert not D[j]%q[j];F=D[j]//q[j]
    assert D==K.scale(F,q)
    return adjust(L,F),K.d

def rational_count(L,m):
    n=len(L);rows=[];norm=[];C=[];remain=list(map(Q,map(len,L)))
    while True:
        i=next((i for i,r in enumerate(remain) if r),None)
        if i is None:break
        assert remain[i]>0
        w=[Q(int(j in L[i]))-sum(c[i]*v[j] for v,c in zip(rows,C)) for j in range(m)]
        s=sum(x*x for x in w);assert s==remain[i]
        a=[sum(w[j] for j in A)/s for A in L]
        remain=[x-s*y*y for x,y in zip(remain,a)]
        assert min(remain,default=0)>=0
        rows.append(w);norm.append(s);C.append(a)
    F=sum(sum(x*y for x,y in zip(a,b))**2*s*t
          for a,s in zip(C,norm) for b,t in zip(C,norm))
    assert F==int(F)
    return adjust(L,int(F)),len(C)
