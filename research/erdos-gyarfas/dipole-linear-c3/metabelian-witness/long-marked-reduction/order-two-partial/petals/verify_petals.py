from itertools import combinations
from math import gcd

R12='102012012102'
R16='1010201201012102'
P12='012102102012'
Q16='0121010210201012'
# Projected exact traces; integer coefficient pairs also work, via supplied
# operations. Positive path coordinates refer to the lifted affine offset.
def trace(w,start,a,b,add,neg):
    s,r,z=start; p=[start]
    for c in w:
        if c=='1':z=add(z,(a,b)[r] if s==0 else neg((a,b)[r]))
        if c=='2':
            assert s==r
            r=1-r
        s=1-s
        p.append((s,r,z))
    return p
def corners(w):
    # Signed x steps in each row between successive switch edges.
    s=r=d=0;out=[]
    for c in w:
        if c=='1':d+=1-2*s
        if c=='2':
            assert s==r
            out.append(d);d=0;r=1-r
        s=1-s
    assert (s,r,d)==(0,0,0)
    assert out[0]==-out[2] and out[1]==-out[3]
    return sorted(abs(x) for x in out[:2])

layouts=[(R12,R16,(2,0),2,0,'10')]
pplus=lambda x,y:(x[0]+y[0],x[1]+y[1])
pneg=lambda x:(-x[0],-x[1])
def pack(P,Q,start,i,j,B,a,b,add,neg,zero):
    p=trace(P,(0,0,zero),a,b,add,neg)
    q=trace(Q,(0,0,start),a,b,add,neg)
    r=trace(B,p[i],a,b,add,neg)
    assert len(P)==12 and len(Q)==16
    assert corners(P)==[1,1] and corners(Q)==[1,2]
    assert p[0]==p[-1] and q[0]==q[-1] and r[-1]==q[j]
    assert len(set(p[:-1]+q[:-1]+r[1:-1]))==29
    return p[:-1]+q[:-1]+r[1:-1]
C=pack(*layouts[0],(1,0),(0,1),pplus,pneg,(0,0))
assert all(0<=v[2][0]<=4 and 0<=v[2][1]<=1 for v in C)

I=[(2,6,8,9),(3,8,8,12),(4,2,2,9)]
for k,s,j,W in I:
    C=pack(P12,Q16,s,0,j,'10',1,k,int.__add__,int.__neg__,0)
    assert max(x[2] for x in C)-min(x[2] for x in C)==W
plus11=lambda x,y:(x+y)%11
neg11=lambda x:(-x)%11
pack(P12,'0101210210102012',6,0,8,'10',1,3,plus11,neg11,0)

# Different implementation: physical colored graph on m states per site.
# Check literal affine closures in all three predicted output lengths
# without using symbolic formulas for their commutators or conjugates.
def raw(m,T,a,b,n,P,Q,s,i,j,B):
    G={}
    for r,e in enumerate((a,b)):
        for x in range(m):
            l=(0,r,x); z=(1,r,x); u=(1,r,(T*x+e)%m)
            for c,v in [('0',z),('1',u)]:
                assert (l,c) not in G and (v,c) not in G
                G[l,c]=v;G[v,c]=l
            if r==0:
                v=(1,1,x)
                G[l,'2']=v;G[v,'2']=l
    def follow(v,w):
        out=[v]
        for c in w:
            v=G[v,c];out.append(v)
        return out
    A0=(0,0,0)
    A=follow(A0,P[:i])[-1]
    P=P[i:]+P[:i]
    Q=Q[j:]+Q[:j]
    M=B+Q+B[::-1]
    gain=lambda w:follow(A,w)[-1][2]
    p=(gain(P)-A[2])%m
    q=(gain(M)-A[2])%m
    # Compare by direct projection; bridge coordinates are permitted to
    # move within J, so start value of Q need not literally equal s.
    assert (gain(P)-A[2])%n==0 and (gain(M)-A[2])%n==0
    if q==0:
        u=follow(A,B)[-1]
        path=follow(u,Q)
    elif p==q:
        path=follow(A,P+M[::-1])
    elif p==(-q)%m:
        path=follow(A,P+M)
    else:
        assert p
        path=follow(A,P+M+P[::-1]+M[::-1])
    assert path[0]==path[-1] and len(set(path[:-1]))==len(path)-1
    return len(path)-1

out=[]
for m,T in [(91,27),(91,40),(143,14)]:
    assert gcd(T,m)==1 and gcd(T-1,m)==13
    out.append(raw(m,T,1,2,13,P12,Q16,6,0,8,'10'))
assert sorted(out)==[16,32,64]
print('PASS: generic integer and four cyclic layouts; literal affine graph examples give C16, C32, C64')
