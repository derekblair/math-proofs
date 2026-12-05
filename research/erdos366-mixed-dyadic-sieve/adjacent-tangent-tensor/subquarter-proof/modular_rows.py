"""Exact synthetic controls for a fixed-coefficient unequal-power row."""
from itertools import product
from math import gcd
from sympy import Poly, Symbol, factorint
x=Symbol("x")

def power_roots(a,p,L):
    if L==1:return [0]
    assert gcd(a,L)==1
    sol=[0]; old=1
    for q,e in sorted(factorint(L).items()):
        factors=Poly(x**p-a,x,modulus=q).factor_list()[1]
        roots=[(-int(f.nth(0))*pow(int(f.nth(1)),-1,q))%q for f,m in factors if f.degree()==1]
        qe=q
        for _ in range(1,e):
            new=qe*q
            nxt=[]
            for root in roots:
                deriv=(p*pow(root,p-1,q))%q
                d=((pow(root,p,new)-a)%new)//qe
                if deriv:
                    nxt.append(root+qe*((-d*pow(deriv,-1,q))%q))
                elif d==0:
                    nxt.extend(root+qe*j for j in range(q))
            roots=nxt;qe=new
        mod_prev=pow(old,-1,qe)
        sol=[r+old*((s-r)*mod_prev%qe) for r,s in product(sol,roots)]
        old*=qe
        if not sol:break
    return sorted(sol)

def floor_root(n,p):
    a,b=0,1<<((n.bit_length()+p-1)//p)
    while b-a>1:
        m=(a+b)//2
        if m**p<=n:a=m
        else:b=m
    return a

def row(K,L,p,q,sign,ulo,uhi,vlo,vhi):
    if gcd(K,L)>1:return []
    residues=power_roots((sign*pow(K,-1,L))%L,p,L) if L>1 else [0]
    out=[]
    for r in residues:
        first=ulo+(r-ulo)%L
        for u in range(first,uhi+1,L):
            w=K*u**p-sign
            if w<=0 or w%L:continue
            v=floor_root(w//L,q)
            if vlo<=v<=vhi and K*u**p-L*v**q==sign:out.append((u,v))
    return sorted(out)
