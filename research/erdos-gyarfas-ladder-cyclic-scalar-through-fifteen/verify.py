#!/usr/bin/env python3
"""Cold replay of the order-three/four ladder cases."""
from pathlib import Path
from itertools import combinations, product
from math import gcd
from importlib.util import spec_from_file_location, module_from_spec
import json

ROOT=Path(__file__).resolve().parent
SHARED=ROOT.parent/"erdos-gyarfas-ladder-small-cyclic-scalar-atlas"/"verify.py"
if not SHARED.exists(): SHARED=ROOT.parent/"ladder-small-scalar-publish"/"verify.py"
spec=spec_from_file_location("local_atlas",SHARED)
old=module_from_spec(spec)
spec.loader.exec_module(old)
A=json.loads((ROOT/"charts.json").read_text())
local_keys={(s,q,u,t) for s in old.BASE for q in (3,4) for u in range(1,q) if q%u==0 for t in range(q) if gcd(q,u,t)==1}
bad=set()
for shape,rows in A["profiles"].items():
    for w in rows:
        q,u,t=(w[c] for c in ("m","u","t"))
        local_keys.remove((shape,q,u,t))
        B=[old.trace(shape,r,q,u,t) for r in w["rows"]]
        assert B
        for p,f in set.intersection(*B):
            d=len(f)-1
            values,plus,times,_=old.ops(p,d)
            n=0
            for r in values:
                z=0
                for i in f:z=plus(times(z,r),i%p)
                if z:continue
                n+=1
                bad.add((shape,q,u,t,p,d,r))
            assert n==d
assert not local_keys and len(bad)==89
local_found=set()
for r in A["local"]:
    k,q,u,t,p,d,x=(r[c] for c in ("shape","q","u","t","p","d","r"))
    assert (k,q,u,t,p,d,x) in bad and (k,q,u,t,p,d,x) not in local_found
    old.check_uniform(k,q,u,t,p,d,x,r)
    local_found.add((k,q,u,t,p,d,x))
bad-=local_found
allow=[]
for z in A["order2"]:
    k,n,x,t,p=(z[c] for c in ("shape","q","x","t","p"))
    assert n==2
    old.check_uniform(k,2,1,t,p,1,x,z)
    allow.append((k,x,t,p))
allow=set(allow)
B=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
FIELD=((7,1,3,2),(13,1,3,3),(3,2,4,3),(5,1,4,2),(13,1,4,5))

def check_field(p,d,q,r, data):
    values,plus,times,neg=old.ops(p,d)
    power=[1]
    for j in range(q):power.append(times(power[-1],r))
    assert len(set(power[:-1]))==q and power[-1]==1
    G=list(product(values,range(q)))
    I=(0,0)
    def mul(X,Y):
        x,a=X;y,b=Y
        return plus(x,times(power[a],y)),(a+b)%q
    def inv(X):
        x,a=X;c=(-a)%q
        return neg(times(power[c],x)),c
    def code(C):return tuple(q*x+a for x,a in C)
    def commutes(X,Y):return mul(X,Y)==mul(Y,X)
    def group_inverse(y):return next(x for x in values if times(x,y)==1)
    def recenter(C):
        first=next(x for x in C if x[1])
        second=next(y for y in C if not commutes(first,y))
        x,i=first;y,j=second
        center=times(neg(x),group_inverse(plus(1,neg(power[i]))))
        def shift(t,k):return plus(t,times(plus(1,neg(power[k])),center))
        unit=group_inverse(shift(y,j))
        return tuple((times(unit,shift(t,k)),k) for t,k in C)
    def reverse(C):return tuple(inv(g) for g in C[::-1])
    def vertical(C):
        out=[]
        prefix=I
        for g in C:
            y=mul(prefix,g);out.append(mul(prefix,inv(y)));prefix=y
        return tuple(out)
    def frobenius(C):return tuple((times(x,times(x,x)),3*j%q) for x,j in C)
    def representative(C):
        images=[C,reverse(C),vertical(C),reverse(vertical(C))]
        if d==2:images += [frobenius(D) for D in images]
        return code(C)==min(code(recenter(D)) for D in images)
    def can(k,X,Y):
        u=gcd(X[1],q)
        if u==q:return False
        m=q//gcd(u,Y[1])
        if m==2 and q//u==2:
            return d==1 and (k,power[X[1]],int(Y[1]==X[1]),p) in allow
        if m!=q:return False
        for e in range(1,q):
            if gcd(e,q)==1 and u*e%q==X[1]:
                t=Y[1]*pow(e,-1,q)%q
                if (k,q,u,t,p,d,power[e]) not in bad:return True
        return False
    def chooses(distance,X,Y):
        if commutes(X,Y):return False
        shape=("","theta","b1","b2")[distance]
        if distance==1:
            oriented=((X,inv(Y)),(inv(X),Y))
        else:
            oriented=product((X,inv(X)),(Y,inv(Y)))
        return any(can(shape,U,V) or can(shape,V,U) for U,V in oriented)
    pair={(d,X,Y):chooses(d,X,Y) for d in (1,2,3) for X,Y in product(G,repeat=2)}
    S=set()
    total=0
    for i,j in product(range(4),repeat=2):
        if i==j:continue
        for a,b in product(range(1,q),range(q)):
            X,Y=(0,a),(1,b)
            for U,V in product(G,repeat=2):
                K=iter((U,V))
                C=tuple(X if k==i else Y if k==j else next(K) for k in range(4))
                if any(g[1] for g in C[:i]) or any(not commutes(g,X) for g in C[:j]):continue
                if gcd(q,*(g[1] for g in C))!=1 or not representative(C):continue
                total+=1
                if not any(pair[k-j,C[j],C[k]] for j,k in combinations(range(4),2)):
                    S.add(code(C))

    def edges(C):
        C=[divmod(g,q) for g in C]
        E={}
        def put(a,b,z):
            E[a,b]=z;E[b,a]=inv(z)
        for i in range(5):put(i,5+i,I)
        for i in range(4):
            put(i,i+1,I);put(5+i,6+i,C[i])
        return E
    def follow(E,base,start):
        x,z=start
        assert x==base[0]
        L=[start]
        for x,y in zip(base,base[1:]):
            z=mul(z,E[x,y]);L.append((y,z))
        return L
    def uniform(row):
        E=edges(row["C"])
        ell,Z=row["ell"],row["paths"]
        assert len(Z)==6 and ell in (2,4,8,16,32)
        branch={0:(Z[0][0],I)}
        used={branch[0]}
        for (a,b),T in zip(B,Z):
            U=follow(E,T,branch[a]);assert len(U)==ell+1
            W=set(U[1:-1]);assert len(W)==ell-1 and not used&W
            if b in branch:assert branch[b]==U[-1]
            else:
                assert U[-1] not in used
                branch[b]=U[-1]
                used.add(U[-1])
            assert not used&W
            used.update(W)
        assert len(used)==4+6*(ell-1)
    def direct(row):
        E=edges(row["C"])
        P=[tuple([*range(i+1),5+i,6+i,i+1,*range(i,-1,-1)]) for i in range(4)]
        V=P+[w[::-1] for w in P]
        inv_word=lambda W:[a^4 for a in W[::-1]]
        U,X=row["a"],row["b"]
        for W in U,X:
            assert set(W)<=set(range(8)) and all(W.count(j)==W.count(j+4) for j in range(4))
        H=U+X+inv_word(U)+inv_word(X)
        walk=[0]
        for j in H:
            for v in V[j][1:]:
                if len(walk)>=2 and walk[-2]==v:walk.pop()
                else:walk.append(v)
        while len(walk)>=4 and walk[1]==walk[-2]: walk=walk[1:-1]
        n=len(walk)-1
        assert n==row["len"] and n>0 and not n&(n-1)
        M=follow(E,walk,(walk[0],I))
        assert M[0]==M[-1] and len(set(M[:-1]))==n
    solved=set()
    for row in (r for f in data["chunks"] for r in json.loads((ROOT/f).read_text())):
        z=tuple(row["C"])
        assert z in S and z not in solved
        if row.get("ell"):uniform(row)
        else:direct(row)
        solved.add(z)
    assert sorted(S-solved)==sorted(map(tuple,data["pending"]))
    return total,len(solved),len(S-solved)

assert len(A["full"])==len(FIELD)
print(f"27 local profiles: {len(local_found)} finite witnesses, {len(bad)} finite residual chart roots (addressed in the full graph below)")
for F,c in zip(FIELD,A["full"]):
    assert list(F)==c["field"]
    print(F,check_field(*F,c))

def special_p13(q):
    p=13
    rho={6:4,12:2}[q]
    angles={6:(0,2,3,4),12:(0,3,4,6,8,9)}[q]
    K=[pow(rho,j,p) for j in range(q)]
    def mul(X,Y):return (X[0]+K[X[1]]*Y[0])%p,(X[1]+Y[1])%q
    def inv(X):
        b=(-X[1])%q
        return -K[b]*X[0]%p,b
    def normal(A):
        z=next(x for x,a in A if a==0 and x)
        return tuple((x*pow(z,-1,p)%p,a) for x,a in A)
    def pair(k,X,Y):
        if mul(X,Y)==mul(Y,X):return False
        shape=("","theta","b1","b2")[k]
        m=q//gcd(q,X[1],Y[1])
        if m>=5:return True  # By the previously replayed atlas, in characteristic 13.
        if m<3:return False
        orientations=((X,inv(Y)),(inv(X),Y)) if k==1 else product((X,inv(X)),(Y,inv(Y)))
        for U,V in orientations:
            for A,B in ((U,V),(V,U)):
                a,b=A[1],B[1]
                if not a:continue
                u=gcd(a,q)//(q//m)
                for e in range(1,m):
                    if gcd(e,m)==1 and u*e*(q//m)%q==a:
                        t=b//(q//m)*pow(e,-1,m)%m
                        if (shape,m,u,t,p,1,K[e*(q//m)]) not in bad:return True
        return False
    total=0
    for X in product(angles,repeat=4):
        if gcd(q,*X)!=1 or 0 not in X:continue
        k=X.count(0)
        for Y in product(range(p),repeat=k):
            if next((x for x in Y if x),0)!=1:continue
            U=iter(Y)
            A=tuple((0,a) if a else (next(U),0) for a in X)
            if A>normal(tuple(inv(g) for g in A[::-1])):continue
            total+=1
            assert any(pair(j-i,A[i],A[j]) for i,j in combinations(range(4),2))
    assert total=={6:204,12:480}[q]
    return total
print("Characteristic 13 centered mixed-angle cases:",[special_p13(q) for q in (6,12)])
