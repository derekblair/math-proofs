"""Exact two-port K4 affine fibres and exceptional branch-pinned cuts."""
from functools import cache, reduce
from itertools import product
from pathlib import Path
from collections import Counter
from transfer import census,compose,FIRST,eval_word
import json

def tr(s):
    return tuple(s) if isinstance(s[0],int) else tuple(map(tr,s))

def terminal(t):
    return isinstance(t,tuple) and isinstance(t[0],int) and t[0]>=0

def paths(t,pre=()):
    if terminal(t):return []
    return [(*pre,0),(*pre,1),*paths(t[0],(*pre,0)),*paths(t[1],(*pre,1))]

def edit(t,p):
    if not p:return (-1,(-2,t))
    a,b=t
    return (edit(a,p[1:]),b) if p[0]==0 else (a,edit(b,p[1:]))

def nums(c):
    return [x for x in (1,2,3) if x!=c]

def pack(u,v,h,k):
    return (h<<(2*u))^((h^k)<<(2*v))

@cache
def prof(t,c,x,y):
    if t in (-1,-2):
        return frozenset((0,)) if c==(x if t==-1 else y) else frozenset()
    if terminal(t):
        u,v=t
        return frozenset(pack(u,v,a,c) for a in nums(c))
    l,r=t
    return frozenset(z^w for a in nums(c) for z in prof(l,a,x,y) for w in prof(r,c^a,x,y))

@cache
def literal(t,c):
    """Independent literal proper palette evaluation, retaining both ports."""
    if t==-1:return [(c,0,0)]
    if t==-2:return [(0,c,0)]
    if terminal(t):
        u,v=t
        return [(0,0,pack(u,v,a,c)) for a in nums(c)]
    l,r=t
    return [(a^d,b^e,z^w) for v in nums(c) for a,b,z in literal(l,v)
            for d,e,w in literal(r,c^v)]

def bits(t,selected):
    if t in (-1,-2):return int(t==selected)
    if terminal(t):return 0 # after merging the four ordinary K4 labels
    return tuple(bits(v,selected) for v in t)

@cache
def pin(t):
    if isinstance(t,int):return (t,1-t)
    C,D=map(pin,t)
    f=[C[b]+D[b] for b in (0,1)]
    return tuple(min(f[v]+(p!=v) for v in (0,1)) for p in (0,1))

def edges():
    D=list(map(tr,json.loads(Path(__file__).with_name('BLOCKS.json').read_text())))
    hist=Counter();exception=[]; pure=0
    for i,t in enumerate(D):
        P=paths(t)
        assert len(P)==10
        for path in P:
            q=edit(t,path)
            Z={(x,y):set() for x,y in product((1,2,3),repeat=2)}
            for a,b,k in literal(q,1):
                Z[a,b].add(k)
            K=[set() for _ in range(4)]
            Eh=[]
            for (x,y),w in Z.items():
                assert w==prof(q,1,x,y)
                assert all(reduce(int.__xor__,(z>>(2*j)&3 for j in range(4)))==1^x^y for z in w)
                hist[len(w)]+=1
                K[x^y].update(w)
                if 0<len(w)<64:
                    assert len(w)==62 and (x,y)==(1,1)
                    Eh.append((x,y))
            assert all(len(z)==64 for z in K)
            pure+=len(K)
            if Eh:
                assert Eh==[(1,1)] and all(Z.values())
                assert all(pin(bits(q,e))==(1,2) for e in (-1,-2))
                exception.append((i,path))
    assert hist==Counter({0:16,62:4,64:340})
    assert exception==[(i,(1,j)) for i in (0,3) for j in (0,1)]
    assert pure==160
    assert pin((0,(1,0)))==(1,2)
    print('exact two-port fibres',sorted(hist.items()),'exceptional positions',exception)
    print('all',pure,'pure-rare conditional fibres full; matching rare pins (1,2) for 3-leaf surrogate')

def thin():
    B=census()
    W={w:s for s,w in B.items()}
    Q=[]
    for state,w in B.items():
        if '0' in w and '1' in w and min(r.bit_count() for r in state[0] if r)<2:
            Q.append(w)
    assert set(Q)=={'01','10','010','101'}
    for w in Q:
        # Each prefix state admits only the displayed prefix+letter predecessor;
        # therefore the corresponding word is literal, not just a short rep.
        for n in range(1,len(w)+1):
            goal=eval_word(w[:n])
            r=[(p,str(c)) for s,p in B.items() for c in (0,1) if compose(s,c)==goal]
            assert r==[(w[:n-1],w[n-1])],(w,n,r)
        R,_=W[w]
        if len(w)==2:
            assert [R[i] for i in (0,4,8)]==[12,10,6]
        else:
            assert all(R[3*i+j].bit_count()>=2 for i in range(3) for j in range(3) if i!=j)
    print('closure identifies literal thin words only',sorted(Q))
if __name__=='__main__':
    edges();thin()
