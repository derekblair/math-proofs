from itertools import product
from collections import Counter,deque
from random import Random
from lower_ambiguity import decide,exact_pump,search,value

def clip_search(u,M,v,k):
    """Independent fixed-threshold saturating count-vector automaton."""
    B=k+1
    def tr(x,c):
        return tuple(min(B,sum(p*row[j] for p,row in zip(x,M[c]))) for j in range(len(v)))
    step=lambda x:[(tr(x,c),c) for c in range(len(M))]
    R=search([tuple(min(B,p) for p in u)],step)
    F=[x for x in R if 0<sum(p*q for p,q in zip(x,v))<=k]
    inverse={}
    for x in R:
        for y,c in step(x):inverse.setdefault(y,[]).append((x,c))
    keep=set(search(F,lambda x:inverse.get(x,())))
    deg={x:sum(y in keep for y,_ in inverse.get(x,())) for x in keep}
    q=deque(x for x in keep if deg[x]==0)
    popped=0
    while q:
        x=q.popleft();popped+=1
        for y,_ in step(x):
            if y not in deg:continue
            deg[y]-=1
            if not deg[y]:q.append(y)
    return popped<len(keep)

def validate(u,M,v,s):
    x,y,z,q,p=exact_pump(u,M,v,s)
    h=value(u,M,v,x+y*q+z)
    assert h>0
    assert all(value(u,M,v,x+y*(q+p*r)+z)==h for r in range(1,4))
    return h

def random_tests():
    rng=Random(702822);counts=Counter()
    for d in range(1,5):
        for _ in range(125):
            u=tuple(rng.randrange(2) for _ in range(d))
            v=tuple(rng.randrange(2) for _ in range(d))
            M=[tuple(tuple(rng.randrange(3) if rng.randrange(3)==0 else 0
                           for _ in range(d)) for _ in range(d))
               for _ in range(rng.randrange(1,4))]
            w=decide(u,M,v)
            for k in (1,2,3,5):
                if clip_search(u,M,v,k):assert w is not None
                counts['threshold']+=1
            if w is not None:
                h=validate(u,M,v,w)
                if h<=8:
                    assert clip_search(u,M,v,h)
                counts['positive witnesses']+=1
            elif d<=2:
                N=3**d-2**d
                for n in range(6):
                    for z in product(range(len(M)),repeat=n):
                        s=value(u,M,v,z)
                        assert s==0 or s>=1+n//N
                        counts['degree lower bound']+=1
            counts['matrices']+=1
    print(dict(counts))

def dfa_expected(D):
    starts=tuple(0 for _ in D)
    return any(all(s[i] in A for i,(_,A) in enumerate(D))
           for s in search([starts],lambda z:[
                (tuple(T[z[i]][c] for i,(T,_) in enumerate(D)),c) for c in range(2)]))

def dfa_reduce(D):
    """0,1 originals; # = 2, tick = 3. Weighted matrix construction."""
    n=2+sum(len(T)+1 for T,A in D)
    M=[[[0]*n for _ in range(n)] for _ in range(4)]
    u=[0]*n;v=[0]*n
    u[0]=v[1]=1;M[0][0][0]=M[1][0][0]=M[2][0][1]=M[3][1][1]=1
    t=2
    for T,A in D:
        tail=t+len(T)
        u[t]=v[tail]=1
        for j,step in enumerate(T):
            for c,s in enumerate(step):M[c][t+j][t+s]=2
            if j not in A:M[2][t+j][tail]=1
        M[3][tail][tail]=2
        t=tail+1
    return u,M,v

def hardness_tests():
    r=Random(905);cases=0
    for _ in range(300):
        D=[]
        for i in range(r.randrange(1,4)):
            n=r.randrange(1,4);T=[(r.randrange(n),r.randrange(n)) for _ in range(n)]
            A={j for j in range(n) if r.randrange(2)}
            D.append((T,A))
        a=dfa_expected(D);u,M,v=dfa_reduce(D);b=decide(u,M,v)
        assert (b is not None)==a
        if b:assert validate(u,M,v,b)==1
        cases+=1
    print(cases,'DFA intersection exact differential reductions')

if __name__=='__main__':
    random_tests()
    hardness_tests()
