# Published orbit generator excerpt: derekblair/math-proofs PR #155, image-nine/verify.py.
from itertools import product
from generate import run
def generators(label):
    D=1 if label=='C9' else 2;m=9 if D==1 else 3
    V=tuple(product(range(m),repeat=D))
    Z=(0,)*D
    def actions():
        if D==1:return [((i,),) for i in range(1,m) if i%3]
        return [((x,y),(u,v)) for x,y,u,v in product(range(3),repeat=4) if (x*v-y*u)%3]
    G=actions();I=tuple(tuple(int(i==j) for j in range(D))for i in range(D))
    def at(g,x):return tuple(sum(a*b for a,b in zip(u,x))%m for u in g)
    def mm(G,H):return tuple(tuple(z)for z in zip(*(at(G,c) for c in zip(*H))))
    inv={a:next(b for b in G if mm(a,b)==I)for a in G}
    skip=tuple(tuple((-x)%m for x in row)for row in I)
    todo=[]
    for A in G:
        if A==skip:continue
        if A!=min(mm(mm(B,A),inv[B])for B in G):continue
        B=[C for C in G if mm(A,C)==mm(C,A)]
        cases=[]
        for u,v in product(V,repeat=2):
            if u==v:continue
            if (u,v)!=min((at(C,u),at(C,v)) for C in B):continue
            cases.append((u,v))
        todo.append((m,D,V,Z,A,inv[A],cases))
    return todo


for dim,kind in enumerate(('C9','C3sq')):
    aw,reps,seq,_=run(dim)
    def code(V):
        val=0
        for x in V: val=(3 if dim else 9)*val+x
        return val
    rows=[(code(sum(A,())),[(code(a),code(b)) for a,b in pairs]) for _,_,_,_,A,_,pairs in generators(kind)]
    assert rows==list(seq.items())
    print(kind, 'published exact indexed rows match', len(rows),sum(len(p) for _,p in rows))
