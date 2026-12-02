from profile import C,Q,ignore,refine
from chain import chain_faces
from certify_figures import ORDER,rename_by_walks,edges
from collections import defaultdict,deque
from itertools import product
from functools import lru_cache
from json import load
from sys import argv

VEC=dict(zip(ORDER,load(open('figure_walks.json'))))

def gfrom(F):
    G=defaultdict(set)
    for a,b in edges(F):G[a].add(b);G[b].add(a)
    return G

def gen(i,premium=False):
    if i==0:return (1,22,((0,()),))
    w,r=C[i-1];n=len(w)+1;d=int(36*(Q(17,18)*n-r))
    if i in ignore:return (n,d,((0,()),))
    if i in refine:
        w=refine[i]
        s=n-len(w)-1
        F=[tuple(x+s for x in f) for f in chain_faces(w)]
        B=F
    elif i==12:
        F=B=chain_faces(w)
    else:
        F=VEC[i]['chain'];B=VEC[i]['cells']
    G=gfrom(B)
    T=gfrom(B if premium and i in [29,30] else F)
    for x in range(n-1):
        for H in [G,T]:H[x].add(x+1);H[x+1].add(x)
    Safe=set(range(n))|{u for f in F for u in f}
    assert set(T)<=Safe
    Reach=defaultdict(dict)
    for u in T:
        if u<n:continue
        q=deque([(u,0)]);seen={u}
        while q:
            v,L=q.popleft()
            if v<n:Reach[u][v]=L
            if L<2:
                for z in G[v]-seen:
                    q.append((z,L+1));seen.add(z)
    sig={}
    D={u:(int(len(G[u])==3 and G[u]<=Safe),tuple(sorted(Reach[u].items()))) for u in T if u>=n and Reach[u]}
    def dfs(u,seen,L,R):
        if u==n-1:
            yield L+1-n,tuple(sorted(R))
        else:
            for v in T[u]-seen:
                if v<n:
                    yield from dfs(v,seen|{v},L+1,R)
                elif v in D:
                    V=R
                    if u>=n:
                        V=R|{tuple(sorted((D[u],D[v])))}
                    yield from dfs(v,seen|{v},L+1,V)
    O=tuple(sorted(set(dfs(0,{0},0,frozenset()))))
    return n,d,reduce(O)

@lru_cache(None)
def safer_vertex(a,b):
    # b dominates a: b known saturated whenever a saturated and b has all
    # of a's certified close feet (possibly at smaller distance).
    A,P=a;B,Q=b
    if A>B:return False
    Z=dict(Q)
    return all(i in Z and Z[i]<=d for i,d in P)

@lru_cache(None)
def safer_edge(a,b):
    i,j=a;x,y=b
    return (safer_vertex(i,x) and safer_vertex(j,y)) or (safer_vertex(i,y) and safer_vertex(j,x))

@lru_cache(None)
def safer_portfolio(A,B):
    # B real route: every hazardous edge of it is covered by some edge of A.
    return all(any(safer_edge(x,y) for x in A) for y in B)

def reduce(O):
    return tuple((m,A) for m,A in O if not any(m==n and B!=A and
                 safer_portfolio(A,B) and (not safer_portfolio(B,A) or B<A) for n,B in O))

def mirror(s,O):
    def refl(a):
        d,P=a
        return d,tuple(sorted((s-1-i,c) for i,c in P))
    return reduce(tuple(sorted((m,tuple(sorted(tuple(sorted(map(refl,e))) for e in A))) for m,A in O)))

def data(prem):
    D={(s,d,min(O,mirror(s,O))) for s,d,O in (gen(i,prem) for i in range(37))}
    def order(a,b):
        s,d,A=a; t,e,B=b
        return s==t and d<=e and any(all(any(m==n and safer_portfolio(Q,R) for n,R in S)
                       for m,Q in A) for S in [B,mirror(s,B)])
    T=[a for a in D if not any(b!=a and order(b,a) and (not order(a,b) or b<a) for b in D)]
    return sorted(T)

class Check:
    def __init__(self,k,e,T):
        self.k=k;self.e=e;self.T=T
        self.need=64-k
        self.S={};self.X=[]
        self.tags={}
        for idx,(s,d,O) in enumerate(T):
            for pos in range(k):
                opts=[]
                for R in set((O,mirror(s,O))):
                    options=[]
                    for m,A in R:
                        B=0
                        for X in A:
                            t=tuple(sorted((a,tuple(sorted(((i+pos)%k,v) for i,v in P))) for a,P in X))
                            if t not in self.S:self.S[t]=len(self.X);self.X.append(t)
                            B|=1<<self.S[t]
                        options.append((m,B))
                    opts.append(tuple(sorted(set(options))))
                self.tags[idx,pos]=tuple(sorted(set(opts)))
        print('tag count',len(T),len(self.X),flush=True)
        self.H={}

    @lru_cache(None)
    def conflicts(self,j):
        A=self.X[j]
        P=self.H.get(A)
        if P is not None:return P
        k,e=self.k,self.e
        def close(a,b):
            S,V=a;T,W=b
            if S and min(L for j,L in W)==1:return True
            if T and min(L for i,L in V)==1:return True
            return any(min((i-j)%k,(j-i)%k)+a0+b0<e for i,a0 in V for j,b0 in W)
        B=0
        for i,(a,b) in enumerate(self.X):
            if i==j:continue
            if (close(A[0],a) or close(A[1],b)) and (close(A[0],b) or close(A[1],a)):continue
            B|=1<<i
        self.H[A]=B
        return B

    @lru_cache(None)
    def conflicts_options(self,h):
        z=0
        while h:
            j=(h&-h).bit_length()-1;h&=h-1
            z|=self.conflicts(j)
        return z

    def run(self):
        cap=143-2*self.k;need=self.need
        def words(k,d,A=()):
            if not k:yield A
            for j,(s,b,P) in enumerate(self.T):
                if s<=k and b<=d:yield from words(k-s,d-b,A+(j,))
        def pentagonish(e):
            a,b=sorted(e,key=lambda e:min(d for i,d in e[1]))
            return min(d for i,d in a[1])==1 and min(d for i,d in b[1])==2 and len(b[1])>=2
        cheap=[]
        if self.k>=37:
            P=sum(1<<i for i,E in enumerate(self.X) if pentagonish(E))
            U=sum(1<<i for i,E in enumerate(self.X) if pentagonish(E) and not self.conflicts(i)&P)
            for i in range(len(self.T)):
                X=[{m for m,b in V if b&U==b} for V in self.tags[i,0]]
                cheap.append(set.intersection(*X))
        else:
            for s,d,O in self.T:
                P={m for m,A in O if all(pentagonish(e) for e in A)}
                cheap.append(P)
        # For k=37, exploit a direct budget check if the unconditional
        # safe options of all reflected rows have full ranges.
        if self.k==37:
            assert all(S==set(range(max(S)+1)) for S in cheap)
            G={(0,b):0 for b in range(cap+1)}
            for k0 in range(1,38):
                for d0 in range(cap+1):
                    vals=[G[k0-s,d0-d]+max(cheap[i]) for i,(s,d,_) in enumerate(self.T)
                          if (k0-s,d0-d) in G]
                    if vals:G[k0,d0]=min(vals)
            total=G[37,cap]
            assert total>=need
            print('k37 unconditionally safe full-range sum min',total,'target',need,flush=True)
            return total
        tot=N=bad=hard=0
        for A in words(self.k,cap):
            if A>min(A[i:]+A[:i] for i in range(len(A))):continue
            tot+=1
            if self.e>=21 and self.k>=36:
                Z=1
                for i in A:
                    Z0=Z;Z=0
                    for m in cheap[i]:Z|=Z0<<m
                if (Z>>need)&1:continue
            hard+=1
            n=0;opts=[]
            used=set()
            for j in A:
                raw=self.tags[j,n]
                I=set(range(n,n+self.T[j][0]))
                assert not used&I
                used|=I
                opts.append(raw);n+=self.T[j][0]
            for O in product(*opts):
                N+=1
                mx=[0]*(len(O)+1);masks=[0]*(len(O)+1)
                for j in range(len(O)-1,-1,-1):
                    mx[j]=mx[j+1]+max(m for m,b in O[j])
                    y=masks[j+1]
                    for _,b in O[j]:y|=b
                    masks[j]=y
                @lru_cache(None)
                def solve(i,t,h):
                    if not t:return True
                    if mx[i]<t:return False
                    for m,b in reversed(O[i]):
                        if m<=t and not b&h and solve(i+1,t-m,(h|self.conflicts_options(b))&masks[i+1]):
                            return True
                    return False
                if not solve(0,need,0):
                    bad+=1
                    if bad<=4:print('bad',A,[(self.T[i][0],self.T[i][1],max(m for m,b in self.T[i][2])) for i in A],flush=True)
                    break
        assert bad==0
        print('signatures',self.k,self.e,tot,hard,N,bad,flush=True)
        return tot,hard,N

if __name__=='__main__':
    T=data(True)
    assert Check(36,21,T).run()==(171986,907,26536)
    Check(37,21,T).run()
    # Exactly the three physical types left by the saturation budget at
    # k38; test the larger collection of all positive words on them.
    U=[gen(i,True) for i in [1,30,14]]
    assert Check(38,21,U).run()==(71,35,400)
    if '--full-k38' in argv:
        assert Check(38,21,T).run()==(125257,62643,3160825)

