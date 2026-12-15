from fractions import Fraction
from itertools import combinations, product
from random import Random
from marked_rect import marked_count

class Tape:
    def __init__(self): self.ops=[]
    def leaf(self,v):
        return self.emit('i',None,None,v)
    def emit(self,o,a,b,v):
        r=Node(self,len(self.ops),v)
        self.ops.append((o,a,b))
        return r
    def diff(self,out):
        re=[0]*len(self.ops); re[out.i]=1
        for i in range(len(re)-1,-1,-1):
            o,a,b=self.ops[i]
            if o=='i': continue
            r=re[i]
            if o=='+': da,db=r,r
            elif o=='-': da,db=r,-r
            elif o=='*': da,db=r*b.v,r*a.v
            elif o=='/': da,db=r/b.v,-r*a.v/(b.v*b.v)
            re[a.i]+=da; re[b.i]+=db
        return re
class Node:
    def __init__(self,tp,i,v): self.t,self.i,self.v=tp,i,Fraction(v)
    def n(self,o): return o if isinstance(o,Node) else self.t.leaf(o)
    def __add__(self,o):
        a,b=self,self.n(o); return self.t.emit('+',a,b,a.v+b.v)
    def __sub__(self,o):
        a,b=self,self.n(o); return self.t.emit('-',a,b,a.v-b.v)
    def __mul__(self,o):
        a,b=self,self.n(o); return self.t.emit('*',a,b,a.v*b.v)
    __radd__,__rmul__=__add__,__mul__
    # The integer reference checks trace divisibility; on a tape, this is
    # a reference assertion followed by rational division by the constant.
    def __mod__(self,o): return self.v%o
    def __floordiv__(self,o):
        a,b=self,self.n(o); return self.t.emit('/',a,b,a.v/b.v)

def support(n,W,T):
    out=dict.fromkeys(T,0)
    for a,b in T:
        for c in range(n):
            x,y=tuple(sorted((a,c))),tuple(sorted((b,c)))
            if x in W and y in W: out[a,b]+=W[x]*W[y]
    return out

def once(n,W,T):
    out=0
    for a,b,c in combinations(range(n),3):
        E={(a,b),(b,c),(a,c)}
        if E<=W.keys() and E&T: out+=W[a,b]*W[b,c]*W[a,c]
    return out

def check(n,W,T,D,Q):
    tp=Tape(); X={e:tp.leaf(w) for e,w in W.items()}
    value=marked_count(n,X,T,D,Q)
    if not isinstance(value,Node): value=tp.leaf(value)
    grad=tp.diff(value)
    assert value.v==once(n,W,T)
    assert {e:grad[X[e].i] for e in T}==support(n,W,T)
    g={}
    for lam in [-1,0,1]:
        w={e:lam*v if e in T else v for e,v in W.items()}
        s=support(n,w,T)
        g[lam]=sum(W[e]*s[e] for e in T)
    assert 12*value.v == 8*g[0]+5*g[1]-g[-1]

if __name__=='__main__':
    E=list(combinations(range(4),2))
    k=0
    for state in product(range(3),repeat=len(E)):
        W={e:i-2 for i,(e,s) in enumerate(zip(E,state)) if s}
        T={e for e,s in zip(E,state) if s==2}
        for D,Q in product((1,2),repeat=2): check(4,W,T,D,Q); k+=1
    print(k,'exhaustive fixed-support cases; includes zero marked weights')
    r=Random(5173)
    for _ in range(250):
        n=r.randrange(4,14)
        W={e:r.randrange(-2,3) for e in combinations(range(n),2) if r.randrange(3)}
        T={e for e in W if r.randrange(3)}
        check(n,W,T,r.randrange(1,4),r.randrange(1,4))
    print('250 random cases; both reductions checked against independent literal oracles')
