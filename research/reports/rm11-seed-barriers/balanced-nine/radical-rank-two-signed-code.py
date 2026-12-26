"""Build/check explicit coordinate isometries for signed affine dependency codes."""
from collections import Counter
from pathlib import Path
import sys

def unpack(line):
    s=line.split()
    sign=int(s[2].strip('()'))
    rows=tuple(map(int,s[3:]))
    assert len(rows)==8
    assert 0<=sign<128
    X=[0]+[1<<i for i in range(8)]+[sum((row>>j&1)<<i for i,row in enumerate(rows)) for j in range(7)]
    assert len(set(X))==16
    return tuple(X),sign<<9

def code(X,sign):
    ys=[]
    for j in range(128):
        a=0
        for i,x in enumerate(X[9:]):
            if j>>i&1:a^=x
        mask=(j<<9)|(a<<1)|((j.bit_count()+a.bit_count())%2)
        sg=(sign&mask).bit_count()&1
        ys.append((mask,sg))
    return tuple(ys)

def matching(A,B,fixed=()):
    def initial(code):
        return tuple(tuple(m for m,s in code if (m.bit_count(),s)==p) for p in tags)
    tags=sorted({(m.bit_count(),s) for m,s in A}|{(m.bit_count(),s) for m,s in B})
    ap,bp=initial(A),initial(B)
    if tuple(map(len,ap))!=tuple(map(len,bp)):return None
    def cut(P,i):
        bit=1<<i
        return tuple(k for C in P for k in (tuple(x for x in C if not x&bit),tuple(x for x in C if x&bit)))
    def nonempty(P):
        return tuple(v for v in P if v)
    def prepare(P, rem):
        if not rem:return []
        # Choose a column that splits the current codeword partition.
        best=max(rem,key=lambda a:sum(bool(c) for c in cut(P,a)))
        term=cut(P,best)
        return [(best,tuple(map(len,term)))]+prepare(nonempty(term),[x for x in rem if x!=best])
    p=[-1]*16
    right=list(range(16))
    for a,b in fixed:
        assert p[a]==-1 and b in right
        x,y=cut(ap,a),cut(bp,b)
        if tuple(map(len,x))!=tuple(map(len,y)):return None
        ap,bp=nonempty(x),nonempty(y)
        p[a]=b
        right.remove(b)
    steps=prepare(ap,[i for i,v in enumerate(p) if v==-1])
    def rec(i,P,right):
        if i==len(steps):return tuple(p)
        a,profile=steps[i]
        for b in right:
            Q=cut(P,b)
            if tuple(map(len,Q))!=profile:continue
            p[a]=b
            m=rec(i+1,nonempty(Q),tuple(x for x in right if x!=b))
            if m is not None:return m
        return None
    return rec(0,bp,tuple(right))

def verify(A,B,p):
    assert sorted(p)==list(range(16))
    transformed={ (sum(1<<p[i] for i in range(16) if m>>i&1),s) for m,s in A }
    assert transformed==set(B)

if __name__=='__main__':
    names=[ln.strip() for ln in Path(sys.argv[1]).read_text().splitlines() if ln.startswith('inverse match ')]
    cs=[code(*unpack(ln)) for ln in names]
    reps=[];out=[]
    for i,A in enumerate(cs):
        for j in reps:
            p=matching(A,cs[j])
            if p is not None:
                verify(A,cs[j],p)
                out.append((j,p));break
        else:
            reps.append(i)
            out.append((i,tuple(range(16))))
    assert len(names)==1011 and reps==[0,636]
    assert sorted(Counter(k for k,p in out).values())==[175,836]
    assert sum(m.bit_count()==4 for m,s in cs[0])==8
    assert sum(m.bit_count()==4 for m,s in cs[636])==0
    for i,j in enumerate(reps):print('class',i,j,names[j],sum(k==j for k,p in out),flush=True)
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(''.join(f'{j} '+''.join(format(x,'x') for x in p)+'\n' for j,p in out))
