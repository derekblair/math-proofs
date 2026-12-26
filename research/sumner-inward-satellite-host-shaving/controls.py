"""Independent orientation witnesses for both branches of the shorter-host proof."""
from itertools import combinations
from random import Random
from collections import Counter

def bits(x):
    while x:
        z=x&-x;x^=z;yield z.bit_length()-1
def bm(vs):return sum(1<<v for v in vs)
def first(x):assert x;return (x&-x).bit_length()-1
def picks(x,k):
    q=[]
    for y in bits(x):
        if len(q)==k:break
        q.append(y)
    assert len(q)==k
    return q
def inm(O):
    m=len(O);f=(1<<m)-1
    return [f^(1<<i)^o for i,o in enumerate(O)]
def tour(m,s):
    O=[0]*m
    for i,j in combinations(range(m),2):
        if s&1:O[j]|=1<<i
        else:O[i]|=1<<j
        s>>=1
    return O
def random_tour(m,R):
    return tour(m,R.getrandbits(m*(m-1)//2))
def balanced(m):
    k=m|1
    return [sum(1<<((i+j)%k) for j in range(1,k//2+1) if (i+j)%k<m)
            for i in range(m)]
def split(m,h,tau,s,stress=False):
    l=m-h
    H=balanced(h);L=balanced(l);F=((1<<l)-1)<<h
    O=[v|F for v in H]+[o<<h for o in L]
    flips=0
    if stress:
        a=h;I=inm(O);need=I[a].bit_count()-(tau+s-1)
        elig=[i for i in range(h) if I[i].bit_count()<tau-1]
        for i in elig[:need]:
            O[i]^=1<<a;O[a]^=1<<i;flips+=1
    return O,flips

# Components are (order, directed local arc list), with local root 0.
def small(R,b):
    return b,tuple((i,(j:=R.randrange(i))) if R.randrange(2) else ((j:=R.randrange(i)),i)
                    for i in range(1,b))
def cap(b):return 1 if b==1 else 2*b-2
def capforest(F):
    A=u=0
    for b,E in sorted(F,key=lambda x:cap(x[0])-x[0],reverse=True):
        A+=b;u=max(u,A+cap(b)-b)
    return A,u-A
def costs(F):
    ps=list(map(capforest,F))
    return sum(m for m,d in ps),max([0]+[d for m,d in ps])

def choose_root(O,S,r):
    p=max(bits(S),key=lambda v:(O[v]&S).bit_count())
    assert (O[p]&S).bit_count()>=r
    return p

def branch_in_host(C,O,M):
    n,edges=C;I=inm(O)
    # Independent direct arc-injection search, restricted to the declared pool.
    p=[-1]*n
    def search(i,U):
        if i==n:return True
        Q=U
        for a,b in edges:
            if a==i and p[b]>=0:Q&=I[p[b]]
            if b==i and p[a]>=0:Q&=O[p[a]]
        for v in bits(Q):
            p[i]=v
            if search(i+1,U^(1<<v)):return True
        p[i]=-1
        return False
    assert search(0,M), (C,M)
    return p

def certify(d,r,heads,F,O):
    s=len(heads);w=r+s
    assert len(F)==w and all(0<=q<r for q in heads) and 1<=s<=r
    A,delta=costs(F);AX,DX=costs(F[r:]);tau=d+A
    n=1+w+d+A;m=2*n-3-s;assert len(O)==m
    W=AX+s-1+DX
    assert d>=w+delta
    if s>1:
        assert tau>W
        assert all(tau-2*r-t+1-((2*tau-1-t)*t)//(2*(tau-W))>=s for t in range(s))
    I=inm(O);L=bm(i for i,a in enumerate(I) if a.bit_count()>=tau)
    H=((1<<m)-1)^L;ell=L.bit_count();h=H.bit_count()
    assert ell>=2*w-s and tau>=1
    J=[[] for _ in range(r)]
    for j,q in enumerate(heads):J[q].append(j)
    p=choose_root(O,L,r)
    sat=[-1]*s;q=[-1]*r;poor=0;cross=0
    if (O[p]&L).bit_count()>=w:
        regime='rich-out'
        B=bm(picks(O[p]&L,w))
        for i,group in enumerate(J):
            if not group:continue
            z=max(bits(B),key=lambda x:(I[x]&B).bit_count())
            assert B.bit_count()>=2*len(group)
            q[i]=z
            vv=picks(I[z]&B,len(group))
            for j,x in zip(group,vv):sat[j]=x
            B^=bm([z]+vv)
        for i,z in zip([i for i,v in enumerate(q) if v<0],bits(B)):q[i]=z
        assert all(O[p]>>v&1 for v in q+sat)
    else:
        regime='score-split'
        t=ell-(2*w-s)
        assert 0<=t<s and h==2*tau-1-t
        cross=sum((O[v]&H).bit_count() for v in bits(L))
        assert 2*cross<=h*t
        LL=bm(v for v in bits(L) if I[v].bit_count()>=tau+s)
        poor=ell-LL.bit_count()
        assert poor<=t and LL.bit_count()>=2*r
        if s==1:
            assert t==0 and all((O[v]&L)==L and (I[v]&H).bit_count()==tau-1 for v in bits(H))
        p=choose_root(O,LL,r);q=picks(O[p]&LL,r)
        good=bm(v for v in bits(H) if (I[v]&H).bit_count()>=W)
        if s>1:assert h-good.bit_count()<=h*t//(2*(tau-W))
        assert all((I[v]&good).bit_count()>=s for v in q)
        for i,group in enumerate(J):
            if not group:continue
            Q=I[q[i]]&good
            assert Q.bit_count()>=len(group)
            vv=picks(Q,len(group))
            for j,x in zip(group,vv):sat[j]=x
            good^=bm(vv)
    assert len(set([p]+q+sat))==w+1 and all(O[x]>>q[i]&1 for x,i in zip(sat,heads))
    allused=bm([p]+q+sat)
    witness_edges=[(p,v) for v in q]+[(sat[j],q[i]) for j,i in enumerate(heads)]
    # Reserve the valid low-regime H satellites and embed their own forests first.
    targets=q+sat
    order=list(range(r,w))+list(range(r))
    for i in order:
        v=targets[i]
        for C in sorted(F[i],key=lambda C:cap(C[0])-C[0],reverse=True):
            M=I[v]&~allused
            if regime=='score-split' and i>=r:M&=H
            assert M.bit_count()>=cap(C[0])
            X=branch_in_host(C,O,bm(picks(M,cap(C[0]))))
            assert not (bm(X)&allused)
            allused|=bm(X)
            witness_edges.append((X[0],v))
            witness_edges.extend((X[a],X[b]) for a,b in C[1])
    Q=picks(I[p]&~allused,d)
    witness_edges.extend((v,p) for v in Q)
    allused|=bm(Q)
    assert allused.bit_count()==n and len(witness_edges)==n-1
    assert all(O[a]>>b&1 for a,b in witness_edges)
    assert bm({a for e in witness_edges for a in e})==allused
    return regime,poor,cross

def main():
    stats=Counter()
    for v in range(1<<15):
        reg,poor,cross=certify(2,1,[0],[[],[]],tour(6,v))
        stats['all-labelled-order6',reg]+=1
    R=Random(17122026)
    for z in range(240):
        r=R.randrange(1,6);s=1
        a=[R.randrange(r)]
        F=[[small(R,R.randrange(1,6)) for _ in range(R.randrange(3))] for i in range(r+s)]
        A,D=costs(F);d=r+s+D;n=1+d+r+s+A;m=2*n-4;tau=d+A
        for kind,O in [('seeded',random_tour(m,R)),('dominated split',split(m,2*tau-1,tau,s)[0])]:
            reg,poor,cross=certify(d,r,a,F,O)
            stats['minimal s=1',kind,reg]+=1
    poor_seen=0;cross_seen=0;distributed=0
    for z in range(180):
        r=R.randrange(2,8);s=R.randrange(2,r+1);a=[R.randrange(r) for _ in range(s)]
        distributed+=len(set(a))>1
        F=[[small(R,R.randrange(1,6)) for _ in range(R.randrange(3))] for i in range(r+s)]
        A,D=costs(F);d=(8*(r+s)+2)//3+D;n=1+d+r+s+A;m=2*n-3-s;tau=d+A
        reg,poor,cross=certify(d,r,a,F,random_tour(m,R));stats['many satellites', 'seeded',reg]+=1
        for t in range(s):
            O,flips=split(m,2*tau-1-t,tau,s,stress=(s>=3 and t==2))
            reg,poor,cross=certify(d,r,a,F,O)
            stats['many satellites','near-score equality',reg]+=1
            poor_seen+=bool(poor);cross_seen+=bool(cross)
            assert reg=='score-split'
    assert poor_seen>0 and cross_seen>0 and distributed>0
    print('control checks:',sorted(stats.items()))
    print('near-equality hosts with actual poor L vertices',poor_seen,'with wrong-side cross arcs',cross_seen)
    print('distributed satellite templates',distributed,'all witnessed')
if __name__=='__main__':main()
