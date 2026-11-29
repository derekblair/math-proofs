"""Actual 3-DSP shared-support affine barrier, with internal swap blockers only."""
from collections import Counter
from heapq import heappop,heappush
from itertools import product
from exact_check import model

def realize(N):
    P=model(N)
    U=max(max(z) for z in P)
    O=[(10+40*i)*U+3*i*N for i in range(3)]
    old=lambda i,r:i*N+r
    anc=lambda i:3*N+i
    g=3*N+3
    src=lambda i:g+1+i
    dst=lambda i:g+4+i
    Q=[tuple(O[i//N]+i%N+b for b in z) for i,z in enumerate(P)]
    Q.extend(tuple(O[i]+N-4*U*(h==(i+1)%3) for h in range(3)) for i in range(3))
    Q.append(tuple(O[0]+10*U+N+b for b in (5*U,8*U,0)))
    T=max(max(row) for row in Q)+20*U
    A=[[] for _ in range(3*N+10)]
    arc_labels={}
    def add(u,v,w,declared=None):
        assert w>0 and (u,v) not in arc_labels
        A[u].append((v,w));arc_labels[u,v]=declared
        if u<=g and v<=g:
            assert all(Q[v][h]-Q[u][h]<=w for h in range(3)),(u,v,w,Q[u],Q[v])
            assert [h for h in range(3) if Q[v][h]-Q[u][h]==w]==[declared]
    def tight(u,v,h):
        add(u,v,Q[v][h]-Q[u][h],h)
    for i in range(3):
        # Both the entire own chain and its final nonterminal anchor.
        h=(i+1)%3
        for r in range(N-1):tight(old(i,r),old(i,r+1),i)
        tight(old(i,N-1),anc(i),i)
        add(anc(i),dst(i),T-Q[anc(i)][i],i)
        add(src(i),old(i,0),Q[old(i,0)][i],i)
        for r in range(N):
            v=old(i,r)
            tight(anc(i),v,h)
            if i==0:tight(v,g,1)
            else:add(v,dst(h),T-Q[v][h],h)
            # Realize the third distance coordinate without making this
            # vertex useful as a shortcut for the assigned other label.
            third=(i+2)%3
            add(src(third),v,Q[v][third],third)
    add(src(1),anc(0),Q[anc(0)][1],1)
    add(src(0),anc(2),Q[anc(2)][0],0)
    add(src(2),g,Q[g][2],2)
    tight(g,anc(1),2)
    add(g,dst(1),T-Q[g][1],1)
    return P,Q,A,T,src,dst,anc,g

def verify(N):
    P,Q,A,T,src,dst,anc,g=realize(N)
    def dijk(s,A):
        D={s:0}; q=[(0,s)]
        while q:
            a,u=heappop(q)
            if D[u]!=a:continue
            for v,w in A[u]:
                b=a+w
                if b<D.get(v,b+1):D[v]=b;heappush(q,(b,v))
        return D
    Rev=[[] for _ in A]
    for u,R in enumerate(A):
        for v,w in R:Rev[v].append((u,w))
    support=[set() for _ in A];paths=[];old=3*N
    for h in range(3):
        F=dijk(src(h),A);B=dijk(dst(h),Rev)
        assert F[dst(h)]==T
        for v in range(old):
            assert F[v]==Q[v][h]
        E=set()
        for u,R in enumerate(A):
            if u not in F:continue
            for v,w in R:
                if v in B and F[u]+w+B[v]==T:E.add((u,v));support[u].add(h);support[v].add(h)
        # Ordinary foreign-terminal pruning cannot affect these supports.
        assert not any(src(j) in set(sum([list(e) for e in E],[])) or
                       dst(j) in set(sum([list(e) for e in E],[])) for j in range(3) if j!=h)
        def enumerate_paths(path):
            v=path[-1]
            if v==dst(h):
                yield path
                return
            for u,w in A[v]:
                if (v,u) in E:yield from enumerate_paths(path+(u,))
        R=list(enumerate_paths((src(h),)))
        assert len(R)==N+1
        base=(src(h),*range(h*N,(h+1)*N),anc(h),dst(h))
        assert R.count(base)==1
        assert all(anc((h-1)%3) in r and anc(h) not in r for r in R if r!=base)
        assert all(not (set(r[1:-1]) & set(base[1:-1])) for r in R if r!=base)
        assert all(g in r for r in R if r!=base and h in (1,2))
        paths.append(R)
    assert all(support[i*N+r]=={i,(i+1)%3} for i in range(3) for r in range(N))
    assert all(support[anc(i)]=={i,(i+1)%3} for i in range(3)) and support[g]=={1,2}
    answer=[]
    for pp in product(*paths):
        if sum(map(len,pp))==len(set(v for R in pp for v in R)):answer.append(pp)
    assert len(answer)==1
    assert all(tuple(R[1:N+1])==tuple(range(i*N,(i+1)*N)) for i,R in enumerate(answer[0]))
    print('N',N,'vertices',len(A),'arcs',sum(map(len,A)),'shared old',3*N,
          'paths per label',N+1,'tuples checked',(N+1)**3,'disjoint',len(answer))
if __name__=='__main__':
    for n in (3,5,7,9,12,20):verify(n)
