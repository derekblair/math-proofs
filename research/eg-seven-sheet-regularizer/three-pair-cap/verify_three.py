"""Independent literal and exact 21-variable truth-table replay."""
from itertools import product
from collections import Counter
from functools import lru_cache
import gzip,sys
from shape_replay import graph

P=7;M=(1<<P)-1
cts=[x.bit_count() for x in range(M+1)]
# Layout index 128*(127*A+B)+C, A,B,C deletion masks. Refuse full
# lists and independently test every pair cap and the total cap.
WIDTH=16
none=b'\0'*WIDTH
def arr():
    legal=bytearray()
    accept=[bytearray()for _ in range(49)]
    sup=[sum(1<<C for C in range(M) if C&R==R).to_bytes(WIDTH,'little')for R in range(M+1)]
    add=[[sum(1<<((i+t)%P)for i in range(P)if S>>i&1)for t in range(P)]for S in range(M+1)]
    for A,B in product(range(M),repeat=2):
        lim=min(7-cts[A],7-cts[B],10-cts[A]-cts[B],6)
        if cts[A]+cts[B]>7 or lim<0:
            legal+=none
            for b in accept:b+=none
            continue
        legal+=sum(1<<C for C in range(M)if cts[C]<=lim).to_bytes(WIDTH,'little')
        for x,y in product(range(P),repeat=2):
            # Translation here maps the actual cycle's first index t
            # to the list index t+y, without trusting scanner's cut.
            req=add[M^(A|add[B][-x%P])][y]
            accept[P*x+y]+=sup[req]
    return int.from_bytes(legal,'little'),[int.from_bytes(a,'little')for a in accept]
LEGAL,OK=arr()
@lru_cache(None)
def hard(rows):
    s=LEGAL
    for x,y in rows:
        s&=OK[x*P+y]
        if not s:return True
    return not s

def verify(line,protect):
    fields=line.split('|')
    keys=list(map(int,fields[0].split()))
    assert len(keys)==9
    Q=tuple(tuple(keys[k:k+3])for k in (0,3,6))
    assert len(set(Q))==3 and len({z for a,b,_ in Q for z in (a,b)})==6
    assert all(4<=a<b<34 and 0<=s<7 for a,b,s in Q)
    words=[]
    for field in fields[1:]:
        a,x,y,k,*verts=map(int,field.split())
        assert a==0 and min(x,y)>=0 and max(x,y)<7
        assert k in (4,8,16,32) and len(verts)==len(set(verts))==k
        assert all(0<=t<238 for t in verts)
        got={}
        for u,v in zip(verts,verts[1:]+verts[:1]):
            u,v=sorted((u,v))
            if (u,v) in protect:continue
            e=(u//7,v//7,(v-u)%7)
            assert e in Q and e not in got
            got[e]=u%7
        assert got==dict(zip(Q,(0,x,y)))
        words.append((x,y))
    assert len(words)==len(set(words)) and hard(tuple(sorted(words)))
    return tuple(sorted(Q)),len(words)
if __name__=='__main__':
    gain=int(sys.argv[1])
    P0=graph((1,1,2,2,1,29),[1,1,gain],())
    p=sys.argv[2];op=gzip.open if p.endswith('.gz')else open
    out=set();counts=Counter()
    for row in op(p,'rt'):
        Q,n=verify(row,P0)
        assert Q not in out
        out.add(Q);counts[n]+=1
        if len(sys.argv)>3:print(3,*(x for e in Q for x in e))
    print('gain',gain,'supports',len(out),'literal phase rows',sum(n*k for n,k in counts.items()),'cached sets',hard.cache_info().misses,'histogram',sorted(counts.items()),file=sys.stderr)
