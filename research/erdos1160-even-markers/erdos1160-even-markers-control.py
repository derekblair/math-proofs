"""Finite exact controls for the three small split-marker collision examples."""
from itertools import product

def check_iso(left,right,f):
    A,mul=left
    B,star=right
    assert set(map(f,A))==set(B)
    assert len(A)==len(B)
    assert all(f(mul(x,y))==star(f(x),f(y)) for x in A for y in A)

def direct(moduli):
    return list(product(*(range(m) for m in moduli))),lambda x,y:tuple((a+b)%m for a,b,m in zip(x,y,moduli))

# Distinct characters on C8 x C16 both lift to C8. Each pullback is C8 x C16 x C4.
P,pmul=direct((8,16))
B,bmul=direct((8,16,4))
omega3=[p for p in P if 8*p[0]%8==0 and 8*p[1]%16==0]
assert len(omega3)==64
counts=[]
for i in range(2):
    chi=lambda p:p[i]%2
    K=[(*p,t) for p in P for t in range(8) if t%2==chi(p)]
    counts.append(sum(map(chi,omega3)))
    check_iso((B,bmul),(K,direct((8,16,8))[1]),lambda x:(x[0],x[1],(x[i]+2*x[2])%8))
assert counts==[32,0]
print("C8-PULLBACK",len(P),len(K),counts)

R,rmul=direct((2,4))
def neg4(a):return (-a)%4
def add4(a,b):return (a+b)%4
def flipV(a):return ((a&1)<<1)|((a>>1)&1)
def addV(a,b):return a^b

def one_module(action,op,j):
    return (list(product(range(4),R)),
            lambda x,y:(op(x[0],action(y[0]) if x[1][j]%2 else y[0]),rmul(x[1],y[1])))
def two_modules(action,op):
    def mul(x,y):
        return (op(x[0],action(y[0]) if x[2][0] else y[0]),
                op(x[1],action(y[1]) if x[2][1]%2 else y[1]),
                rmul(x[2],y[2]))
    return list(product(range(4),range(4),R)),mul

def center_profile(G):
    S,op=G
    Z=[x for x in S if all(op(x,y)==op(y,x) for y in S)]
    return len(Z),sum(op(x,x)==S[0] for x in Z)

for marker,action,op in (("C4",neg4,add4),("V4",flipV,addV)):
    H=two_modules(action,op)
    profiles=[]
    for deleted in range(2):
        Q=one_module(action,op,1-deleted)
        S,mulQ=Q
        profiles.append(center_profile(Q))
        # Add back the other module, deriving its action from the missing parity.
        T=list(product(range(4),S))
        def mulT(x,y):
            return (op(x[0],action(y[0]) if x[1][1][deleted]%2 else y[0]),mulQ(x[1],y[1]))
        if deleted==0:
            check_iso((T,mulT),H,lambda x:(x[0],*x[1]))
        else:
            check_iso((T,mulT),H,lambda x:(x[1][0],x[0],x[1][1]))
    assert profiles==[(8,8),(8,4)]
    print(marker+"-SPLIT",len(H[0]),profiles)
print("EVEN-MARKER-COLLISIONS-PASS")
