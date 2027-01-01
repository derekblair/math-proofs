#!/usr/bin/env python3
"""A bit-small, p-divisible evaluation outside all rational moment poles."""
from itertools import count
from math import factorial
from importlib import import_module

g=import_module("moments")
fast=import_module("balanced-transport")
sat=import_module("saturation")
rat=import_module("rational-coefficients")


class Compact:
    """Drop redundant added generators while preserving every original weight."""
    def __init__(self,model):
        self.model=model
        self.A=model.A
        k=len(self.A)
        self.sat=list(model.sat[:k])
        zero=(0,)*len(self.sat[0])
        path={zero:()}
        for i,a in enumerate(self.sat):
            path.setdefault(a,(i,))
        self.old_indices=[(i,) for i in range(k)]+[None]*(len(model.sat)-k)
        for i in sorted(range(k,len(model.sat)),key=lambda i:sum(model.sat[i])):
            a=model.sat[i]
            for j,b in enumerate(self.sat):
                u=tuple(s-t for s,t in zip(a,b))
                if u in path:
                    path[a]=(j,)+path[u]
                    break
            else:
                path[a]=(len(self.sat),)
                self.sat.append(a)
            self.old_indices[i]=path[a]
        self.sat=tuple(self.sat)

    def path(self,b):
        result=self.model.path(b)
        if result is None:
            return None
        steps,target=result
        return [j for i in steps for j in self.old_indices[i]],target


def specialization(T,weights,B,p):
    """A common good Kronecker specialization for every shift in the path.

    H bounds minor orders; the L1 bound on each entry bounds every integer
    coefficient of every minor polynomial. t exceeds their Cauchy root
    bounds and is p-divisible without being bit-large.
    """
    A=T.A
    H=len(T.vars)
    Gamma=max(max(x) for x in T.vars)
    mass=max(sum(a[i] for a in A) for i in range(len(A[0])))
    U=1+Gamma+B+(1+max(map(abs,weights),default=0))*mass
    t=p*(factorial(H)*U**H+2)
    return tuple(w+t**((H+1)**i) for i,w in enumerate(weights)),t


def residue(model,b,weights,p,*,force_perturbation=False):
    """For A=(a,1), evaluate the original lifted fibre modulo prime p.

    Positive integral last height persists for every saturation column,
    so every fibre term at the lifted target has p-integral factorials.
    Do not transfer this shortcut to arbitrary other configurations.
    """
    assert all(a[-1]==1 for a in model.A)
    assert 0<=b[-1]<p
    assert len(weights)==len(model.A)
    opts=model.path(b)
    if opts is None:return 0
    path,target=opts
    if not path:return 1
    B=sum(target)
    W=tuple(int(a)%p for a in weights)+(0,)*(len(model.sat)-len(weights))
    for D in count(1):
        T=g.Transport(model.sat,D)
        if not force_perturbation:
            try:return rat.mm(fast.apply(T,path,W),p)
            except g.Unforced:pass
        x,t=specialization(T,W,B,p)
        assert not t%p and all((a-w)%p==0 for a,w in zip(x,W))
        try:return rat.mm(fast.apply(T,path,x),p)
        except g.Unforced:continue


def replay():
    vals=0
    # Force the one-point path even when the unperturbed row system would
    # work. The two terms in the fibre give nonempty p-integral answers.
    for p in (2,3,5,7,11):
        A=((0,1),(1,1))
        M=Compact(sat.Saturate(A))
        assert M.sat==A
        for j in (0,(p-1)//2,p-1):
            b=(j,p-1)
            W=((p-1),2%p)
            wanted=rat.mm(sat.literal(A,b,W),p)
            actual=residue(M,b,W,p,force_perturbation=True)
            assert actual==wanted,(p,b,actual,wanted)
            vals+=1
    # Two cells, with determinant singular at all unshifted-zero weights
    # possibly resolved by a p-divisible generic lift. Zero residues must
    # not become false positives.
    assert residue(Compact(sat.Saturate(((0,1),(1,1)))),(1,2),(0,0),3,
                   force_perturbation=True)==0
    # The (1,2) fibre is a genuine original hole, but saturation fills it.
    M=Compact(sat.Saturate(((0,1),(2,1),(3,1))))
    assert M.path((1,2)) is not None
    assert residue(M,(1,2),(1,2,3),3)==0
    print(vals+1,"forced p-divisible evaluations, plus one genuine saturation hole")

if __name__=="__main__":
    replay()
