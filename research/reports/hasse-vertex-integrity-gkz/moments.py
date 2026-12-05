#!/usr/bin/env python3
"""Certified rational moment transport for a fixed normal homogeneous A.

The direct attempt either computes every requested derivative by row-space
forcing or raises Unforced. evaluate() supplies an adaptive, deterministic
interpolation fallback as described in MACAULAY.md.
"""
from fractions import Fraction
from itertools import count
from math import prod


class Unforced(Exception):
    pass


def plus(a, b):
    return tuple(x+y for x,y in zip(a,b))


def layers(A, end):
    L=[{(0,)*len(A[0])}]
    for i in range(end):
        L.append({plus(g,a) for g in L[-1] for a in A})
    return L


def forcing(rows, N, read):
    F=Fraction
    pivot={}
    for values, rhs in rows:
        row={j:F(a) for j,a in values.items() if a}
        r=F(rhs)
        while row:
            j=min(row)
            if j not in pivot:
                a=row[j]
                pivot[j]=({k:c/a for k,c in row.items()}, r/a)
                break
            q,v=pivot[j]
            a=row[j]
            r-=a*v
            for k,c in q.items():
                d=row.get(k,F(0))-a*c
                if d: row[k]=d
                else: row.pop(k,None)
        else:
            if r: raise ArithmeticError("inconsistent moment identities")
    forms={}
    for j in reversed(range(N)):
        if j not in pivot:
            forms[j]=(F(0),{j:F(1)})
            continue
        row,r=pivot[j]
        form={}
        for k,a in row.items():
            if k==j:continue
            e,f=forms[k]
            r-=a*e
            for t,b in f.items():
                c=form.get(t,F(0))-a*b
                if c:form[t]=c
                else:form.pop(t,None)
        forms[j]=(r,form)
    if any(forms[j][1] for j in read):
        raise Unforced("depth does not force the requested derivatives at these weights")
    return [forms[j][0] for j in read]


class Transport:
    def __init__(self,A,depth):
        self.A=tuple(tuple(a) for a in A)
        self.D=depth
        self.B=2*depth+2
        self.zero=(0,)*len(self.A[0])
        L=layers(self.A,self.B+1)
        self.vars=tuple(sorted(set().union(*L)))
        self.U={g:i for i,g in enumerate(self.vars)}
        self.read=tuple(sorted(set().union(*L[:depth+1])))
        self.anchors=[self.U[g] for g in self.read]
        self.euler=tuple(
            (g,self.U[g],tuple(self.U[plus(g,a)] for a in self.A))
            for g in sorted(set().union(*L[:-1]))
        )

    def at(self, path, x):
        F=Fraction
        x=tuple(map(F,x))
        A=self.A
        beta=self.zero
        vals=tuple(F(g==self.zero) for g in self.read)
        for j in path:
            beta=plus(beta,A[j])
            rows=[]
            for g,col,next_cols in self.euler:
                for i,b in enumerate(beta):
                    row={col:g[i]-b}
                    for k,next_col in enumerate(next_cols):
                        row[next_col]=row.get(next_col,0)+A[k][i]*x[k]
                    rows.append((row,0))
            for g,v in zip(self.read,vals):
                rows.append(({self.U[plus(g,A[j])]:1},v))
            vals=forcing(rows,len(self.vars),self.anchors)
        return dict(zip(self.read,vals))[self.zero]


def at_zero(samples):
    return sum(y*prod(Fraction(-s,t-s) for s,_ in samples if s!=t)
               for t,y in samples)


def evaluate(A,path,weights):
    """Exact evaluator, with termination guaranteed under the stated normality.
    path must list a column realization of the target parameter from zero."""
    if not path:return Fraction(1)
    for d in count(1):
        T=Transport(A,d)
        try:
            return T.at(path,weights)
        except Unforced:
            pass
        H=len(T.vars)
        exps=[(H+1)**i for i in range(len(A))]
        maxexp=exps[-1]
        want=len(path)*maxexp+1
        trials=want+len(path)*H*maxexp
        samples=[]
        for t in range(1,trials+1):
            x=[a+t**e for a,e in zip(weights,exps)]
            try:
                samples.append((t,T.at(path,x)))
            except Unforced:
                continue
            if len(samples)==want:
                return at_zero(samples)


if __name__=="__main__":
    # Independent literal exact, including admissible genuine quadratics
    # with zero monomial coefficients and integer boundary shifts.
    import importlib
    from random import Random
    check=importlib.import_module("small-contiguity")
    A=check.A
    rng=Random(203)
    cases=non_g=0
    for k in range(20):
        path=[0]*2+[1]+[2]+[3]*rng.randrange(1,4)+[4]*rng.randrange(1,3)
        rng.shuffle(path)
        beta=(0,0,0)
        for j in path:beta=plus(beta,A[j])
        x=[rng.randrange(1,6) for _ in A]
        if k%3==0:x[k%3]=0
        hit=False
        for d in range(1,4):
            try:
                y=Transport(A,d).at(path,x)
            except Unforced:
                continue
            assert y==check.direct(beta,x),(d,beta,x,y)
            cases+=1
            non_g+=int(0 in x)
            hit=True
            break
        if not hit:print("exact fallback needed",beta,x)
    assert cases==20
    print("general moment backend",cases,"rational targets,",non_g,"zero-weight targets")
