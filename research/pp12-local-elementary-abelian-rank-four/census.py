from itertools import combinations, permutations, product
import sys
V=tuple(range(12))
E=tuple(combinations(V,2))

def move(u,x,y):
    b=u//4
    return 4*b+((u%4)^(x,y,x^y)[b])
def act(F,x,y):
    return tuple(sorted(tuple(sorted((move(u,x,y),move(v,x,y))))for u,v in F))
def crossed(F):
    return all(u//4!=v//4 for u,v in F)
def matchings(L):
    if not L:
        yield ()
        return
    a,*R=L
    for i,b in enumerate(R):
        for M in matchings(R[:i]+R[i+1:]):
            yield ((a,b),)+M
def assigned():
    pairs=[sorted({tuple(sorted((u,move(u,1,2))))for u in range(4*i,4*i+4)})
           for i in range(3)]
    assert all(len(p)==2 for p in pairs)
    for ch in product(range(2),repeat=3):
        for orient in product(range(2),repeat=3):
            L=[]
            for i in range(3):
                j=(i+1)%3
                for t in range(2):
                    u,v=pairs[i][ch[i]][t],pairs[j][1-ch[j]][t^orient[i]]
                    L.append(tuple(sorted((u,v))))
            yield tuple(sorted(L))
def raw(independent):
    if independent:Q=sorted(assigned())
    else:Q=sorted(F for F in matchings(V) if crossed(F) and act(F,1,2)==F)
    assert len(Q)==len(set(Q))==64
    D={tuple(sorted({act(F,x,y)for x in range(4)for y in range(4)}))for F in Q}
    assert len(D)==8
    for F in D:
        assert len(F)==8 and sorted(e for M in F for e in M)==[e for e in E if e[0]//4!=e[1]//4]
    return sorted(D)
def fixed(d,e,f):
    out=[]
    for i,k in enumerate((d,e,f)):
        for u in range(4):
            v=u^k
            if u<v:out.append((4*i+u,4*i+v))
    return tuple(out)
def emit(independent):
    out=[]
    for F in raw(independent):
        for B,C in product(permutations(range(1,4)),repeat=2):
            R=tuple(sorted(F+tuple(fixed(t+1,B[t],C[t])for t in range(3))))
            assert sorted(e for M in R for e in M)==list(E)
            out.append(R)
    assert len(out)==len(set(out))==288
    for F in sorted(out):print(0,*(x for M in F for e in M for x in e))
if __name__=='__main__':emit(len(sys.argv)>1)
