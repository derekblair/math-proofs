#!/usr/bin/env python3
"""A certified modular shortcut; failure never replaces the rational backend."""
from fractions import Fraction
from importlib import import_module
from math import isqrt
from time import perf_counter

g=import_module("moments")

def force_mod(rows,N,read,p):
    pivots={}
    for coeff, rhs in rows:
        row={j:v%p for j,v in coeff.items() if v%p}
        rhs%=p
        while row:
            i=min(row)
            if i not in pivots:
                a=pow(row[i],-1,p)
                pivots[i]=({j:(x*a)%p for j,x in row.items()},rhs*a%p)
                break
            R,b=pivots[i]
            a=row[i];rhs=(rhs-a*b)%p
            for j,x in R.items():
                c=(row.get(j,0)-a*x)%p
                if c:row[j]=c
                else:row.pop(j,None)
        else:
            if rhs:
                raise ArithmeticError("valid finite-field fibre equations cannot disagree")
    forms={}
    for i in reversed(range(N)):
        if i not in pivots:
            forms[i]=(0,{i:1})
            continue
        R,b=pivots[i]
        D={}
        for j,a in R.items():
            if i==j:continue
            c,F=forms[j]
            b=(b-a*c)%p
            for k,x in F.items():
                z=(D.get(k,0)-a*x)%p
                if z:D[k]=z
                else:D.pop(k,None)
        forms[i]=(b,D)
    if any(forms[i][1] for i in read):raise g.Unforced("not forced modulo p")
    return tuple(forms[i][0] for i in read)


class PrimeTransport(g.Transport):
    def mod(self,path,x,p):
        if p<2 or any(p%q==0 for q in range(2,isqrt(p)+1)):
            raise ValueError("modulus must be prime")
        x=[Fraction(a) for a in x]
        if len(x)!=len(self.A):
            raise ValueError("one weight per column is required")
        if any(a.denominator%p==0 for a in x):
            raise g.Unforced("weight has a nonunit denominator")
        x=[a.numerator*pow(a.denominator,-1,p)%p for a in x]
        A=self.A
        if any(min(a)<0 or not any(a) for a in A):
            raise ValueError("requires nonnegative nonzero columns")
        target=tuple(sum(A[j][k] for j in path) for k in range(len(A[0])))
        if max(target)>=p:
            raise g.Unforced("the unit-factorial certificate requires beta_i<p")
        b=self.zero
        vals=tuple(int(z==self.zero) for z in self.read)
        for j in path:
            b=g.plus(b,A[j])
            rows=[]
            for z,i,js in self.euler:
                for k,B in enumerate(b):
                    row={i:z[k]-B}
                    for l,c in enumerate(js):
                        row[c]=row.get(c,0)+A[l][k]*x[l]
                    rows.append((row,0))
            for z,w in zip(self.read,vals):
                rows.append(({self.U[g.plus(z,A[j])]:1},w))
            vals=force_mod(rows,len(self.vars),self.anchors,p)
        return dict(zip(self.read,vals))[self.zero]


def residue(A,path,weights,p,depths=(1,2,3)):
    for d in depths:
        T=PrimeTransport(A,d)
        try:
            return T.mod(path,weights,p), True
        except g.Unforced:
            continue
    x=g.evaluate(A,path,weights)
    return x.numerator*pow(x.denominator,-1,p)%p, False


def replay():
    small=import_module("small-contiguity")
    rank=import_module("rank-windows")
    d=1
    T=PrimeTransport(small.A,d)
    fast=fail=0
    t=perf_counter()
    for p in (11,13,17,19,23,29,31,37):
        for i in range(4):
            path=(0,1,2,0,1)+(3,)*max(0,p-9-i)+(4,)*max(0,p-8-i)
            x=(3,0 if i%2 else 2,3+i,1,1)
            b=T.zero
            for j in path:b=g.plus(b,T.A[j])
            Q=small.direct(b,x)
            exact=Q.numerator*pow(Q.denominator,-1,p)%p
            try:
                y=T.mod(path,x,p)
            except g.Unforced:
                fail+=1
                continue
            assert y==exact
            fast+=1
    assert fast>0
    print("quadratic direct modular certified",fast,"unforced",fail,"elapsed",round(perf_counter()-t,3),flush=True)
    for d in (1,2):
        try:
            F=rank.Fiber([0,0],(0,),[(1,)],{0:(1,1)})
            z=PrimeTransport(F.A,d).mod(F.path(3),F.W,3)
            ans=z*F.scale
            assert ans.numerator*pow(ans.denominator,-1,3)%3==1
            print("signed window at actual weights certified depth",d,flush=True)
            break
        except g.Unforced:
            print("signed window direct modular unforced depth",d,flush=True)


if __name__=="__main__":replay()
