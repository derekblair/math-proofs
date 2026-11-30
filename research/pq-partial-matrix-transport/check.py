from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from random import Random

def controls_rows():
    q=3329
    w=dict(zip(range(-2,3),(1,4,6,4,1)))
    maxima=[]
    for ratio in range(1,q):
        d=Counter()
        for x,y in product(w,repeat=2):
            d[(x+ratio*y)%q]+=w[x]*w[y]
        maxima.append(sum(sorted(d.values(),reverse=True)[:3]))
        assert sum(d.values())==256
    assert max(maxima)==182 and maxima[0]==182
    d=Counter()
    for x,y in product(w,repeat=2):
        d[(x+y)%q]+=w[x]*w[y]
    base={x%q:16*p for x,p in w.items()}
    assert sum(abs(d[x]-base.get(x,0)) for x in set(d)|set(base))==84
    for a in range(1,q):
        mapped={(a*x)%q:p for x,p in w.items()}
        tv=F(sum(abs(mapped.get(z,0)-w.get(z if z<=2 else z-q,0))
               for z in set(mapped)|{x%q for x in w}),32)
        assert (tv==0) == (a in (1,q-1))
        if a not in (1,q-1): assert tv>=F(3,8)
    layers=((1,3,3),(3,7,9),(3,9,13))
    sizes=(1,3,5)
    for i,j in product(range(3),repeat=2):
        a,b=sizes[i],sizes[j]
        assert min(a*b-t*(a+b-t-3) for t in range(min(a,b)+1))==layers[i][j]
    assert sum((2,3,1)[i]*(2,3,1)[j]*layers[i][j] for i,j in product(range(3),repeat=2))==182
    return len(maxima)

def monomial_controls():
    # Exhaust all 4-coordinate signed permutations that could commute with
    # negacyclic shift in two separate degree-two toy blocks.
    n,k=2,2
    N=n*k
    T=[((i//n)*n+(i+1)%n,1 if i%n<n-1 else -1) for i in range(N)]
    valid=set()
    for p,sg in product(permutations(range(N)),product((-1,1),repeat=N)):
        if all((p[T[i][0]],T[i][1]*sg[T[i][0]])==(T[p[i]][0],sg[i]*T[p[i]][1]) for i in range(N)):
            valid.add((p,sg))
    expected=set()
    for pp, shifts, signs in product(permutations(range(k)),product(range(n),repeat=k),product((-1,1),repeat=k)):
        p=[]; sg=[]
        for i in range(k):
            for j in range(n):
                p.append(pp[i]*n+(j+shifts[i])%n)
                sg.append(signs[i]*(-1 if j+shifts[i]>=n else 1))
        expected.add((tuple(p),tuple(sg)))
    assert expected==valid and len(valid)==(2*n)**k*2
    return len(valid)

def transport_bound():
    n,k,q=256,3,3329
    a=(F(3,8)**(2*k)+F(5**(2*k),q**(2*k)-1))**(n//2)
    assert a<F(1,1<<1086)
    assert F(2*n*k,q**(n*k))<F(1,1<<8900)
    assert (2*n)**k*6==805306368

# Pure toy algebra for the partial-column construction, over F13[X]/(X^4+1).
Q=13
def zero():return (0,)*4
def add(a,b):return tuple((x+y)%Q for x,y in zip(a,b))
def sub(a,b):return tuple((x-y)%Q for x,y in zip(a,b))
def mul(a,b):
    r=[0]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[(i+j)%4]=(r[(i+j)%4]+(-1 if i+j>=4 else 1)*x*y)%Q
    return tuple(r)
def dot(a,b):
    r=zero()
    for x,y in zip(a,b):r=add(r,mul(x,y))
    return r

def toy_partial():
    rng=Random(147)
    k,n=3,8
    ring=lambda:tuple(rng.randrange(Q) for _ in range(4))
    vec=lambda:tuple(ring() for _ in range(k))
    ct=0
    for s in range(k+1):
        for _ in range(25):
            common=tuple(vec() for _ in range(s))
            commonE=tuple(ring() for _ in range(s))
            y=vec()
            ucommon=tuple(add(dot(col,y),e1) for col,e1 in zip(common,commonE))
            for i in range(n):
                A=common+tuple(vec() for _ in range(k-s))
                e1=commonE+tuple(ring() for _ in range(k-s))
                sk,err=vec(),vec()
                e2,m=ring(),ring()
                t=tuple(add(dot(row,sk),e) for e,row in zip(err,zip(*A)))
                u=ucommon+tuple(add(dot(col,y),err1) for col,err1 in zip(A[s:],e1[s:]))
                assert u==tuple(add(dot(col,y),er) for col,er in zip(A,e1))
                v=add(add(dot(t,y),e2),m)
                assert sub(v,dot(sk,u))==add(add(m,e2),sub(dot(err,y),dot(sk,e1)))
                ct+=1
    for s in range(4):
        N,G=64,8
        assert 320*s*G+N*(320*(3-s)+128)==1088*N-320*s*(N-G)
    assert [1088*64-320*s*56 for s in range(4)]==[69632,51712,33792,15872]
    return ct

if __name__=="__main__":
    print("exact CBD2 scalar ratio/scale controls:",controls_rows())
    print("toy exhaustive signed-shift automorphisms:",monomial_controls())
    transport_bound()
    print("toy partial-common ciphertext/decryption identities:",toy_partial())
    print("PASS exact TV, transport and wire arithmetic")
