"""Stream selected rank-four coordinates, retaining exact output labels."""
from itertools import product
from heapq import heapify, heappop, heappush
from math import prod
from random import Random
from verify import Z,U,W,V,P,R,all_counts,edit,index,mul

P3=P[:3]
R3=((U,U,U),(U,V,W),(U,W,V))

def axis(data,matrices):
    widths=[len(m[0])for m in matrices]
    strides=[prod(widths[k+1:])for k in range(len(widths))]
    outs=1
    for m,bi,stride in zip(matrices,widths,strides,strict=True):
        buf=[Z]*(outs*len(m)*stride)
        for o in range(outs):
            for j in range(stride):
                line=[data[(o*bi+l)*stride+j]for l in range(bi)]
                for k,row in enumerate(m):
                    terms=[mul(x,y)for x,y in zip(row,line,strict=True)if x!=Z and y!=Z]
                    buf[(o*len(m)+k)*stride+j]=(sum(x for x,y in terms),sum(y for x,y in terms))
        data=buf
        outs*=len(m)
    return data

def stream(rows, prefix, query=False):
    """Merge the increasing admissible subset sequences, one state per row."""
    H=[];fields=[]
    for i,x in enumerate(rows):
        fixed=sum(1<<j for j,v in enumerate(x[:prefix])if query and v==3)
        free=sum(1<<j for j,v in enumerate(x[:prefix])if v==0)
        assert not fixed&free
        H.append((fixed,i,0));fields.append((fixed,free))
    heapify(H)
    while H:
        S,i,m=heappop(H)
        yield S,i,m.bit_count()&1
        fixed,free=fields[i]
        if m!=free:
            nxt=(m-free)&free
            assert nxt>m
            heappush(H,(fixed|nxt,i,nxt))

def get_group(enum,S,current):
    block=[]
    while current is not None and current[0]==S:
        block.append(current[1:])
        current=next(enum,None)
    assert current is None or current[0]>S
    return block,current

def hybrid(A,B,C,d,k,metric=False):
    A=sorted(set(map(tuple,A)));B=sorted(set(map(tuple,B)));C=sorted(set(map(tuple,C)))
    assert all(len(v)==d for v in A+B+C) and 0<=k<=d
    Q=[0]*len(C)
    as_=stream(A,k); bs=stream(B,k); cs=stream(C,k,True)
    a0,b0,c0=next(as_,None),next(bs,None),next(cs,None)
    maxbuf=total=queries=0
    for S in range(1<<k):
        a,a0=get_group(as_,S,a0)
        b,b0=get_group(bs,S,b0)
        c,c0=get_group(cs,S,c0)
        queries+=len(c)
        if not a or not b or not c:
            continue
        keep=[j for j in range(d)if S>>j&1==0]
        F=[P3 if j<k else P for j in keep]
        G=[R3 if j<k else R for j in keep]
        bas=[len(u)for u in F]
        size=prod(bas)
        maxbuf=max(maxbuf,size);total+=size
        left=[Z]*(3**len(keep));right=left[:]
        for idx,_ in a:
            left[index(tuple(A[idx][j]for j in keep),3)]=U
        for idx,_ in b:
            right[index(tuple(B[idx][j]for j in keep),3)]=U
        X=axis(left,F);Y=axis(right,F)
        X=axis([mul(u,v)for u,v in zip(X,Y,strict=True)],G)
        scale=3**len(keep)
        for idx,negative in c:
            off=0
            for j,rb in zip(keep,bas,strict=True):
                ch=C[idx][j];assert 0<=ch<rb
                off=off*rb+ch
            val,imag=X[off];assert imag==0 and val>=0 and val%scale==0
            Q[idx]+=(-1 if negative else 1)*(val//scale)
    assert a0 is None and b0 is None and c0 is None
    assert min(Q,default=0)>=0
    if metric:
        assert maxbuf<=3**k*4**(d-k) and total<=4**d
        assert queries==sum(1<<sum(t==0 for t in v[:k]) for v in C)
        return dict(zip(C,Q)),(maxbuf,total,queries)
    return dict(zip(C,Q))


def hybrid_witness(A,B,C,d,k):
    A=sorted(set(map(tuple,A)))
    reached=next((v for v,a in hybrid(A,B,C,d,k).items() if a),None)
    if reached is None:
        return None
    while len(A)>1:
        h=len(A)//2
        A=A[:h] if hybrid(A[:h],B,[reached],d,k)[reached] else A[h:]
    b=tuple((y%3-a)%3 for y,a in zip(reached,A[0],strict=True))
    assert b in B and edit(A[0],b)==reached
    return A[0],b,reached

def tests():
    rng=Random(417315)
    count=0
    for d in range(0,6):
        for _ in range(25):
            A=[tuple(rng.randrange(3) for j in range(d)) for i in range(rng.randrange(1,18))]
            B=[tuple(rng.randrange(3) for j in range(d)) for i in range(rng.randrange(1,18))]
            C=[tuple(rng.randrange(4) for j in range(d)) for i in range(rng.randrange(1,18))]+[edit(A[0],B[0])]
            V=all_counts(A,B,d)
            for k in range(d+1):
                H,S=hybrid(A,B,C,d,k,True)
                assert H=={v:V[index(v,4)]for v in set(C)}
                count+=1
                if k==d//2:
                    assert hybrid_witness(A,B,C,d,k) is not None
    # Stress every output label, forcing the mixed ordinary/edited inverse.
    A=list(product(range(3),repeat=5));C=list(product(range(4),repeat=5))
    for k in range(6):
        r,s=hybrid(A,A,C,5,k,True)
        assert sum(r.values())==len(A)**2
        assert all(v==2**c.count(0)*3**(c.count(1)+c.count(2))for c,v in r.items())
    print(count,"prefix/all-output comparisons and six complete-cube streams")

if __name__=="__main__":
    tests()
