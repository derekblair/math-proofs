#!/usr/bin/env python3
"""Exact finite controls for context-bounded mobile refresh."""
from collections import Counter
from itertools import combinations, product

def bf(s, fake, mode):
    q=3; M=3; out=Counter()
    for K,L,coeff in product(product(range(q),repeat=M),product(range(q),repeat=M),
                             product(range(q),repeat=s)):
        R=[sum(c*pow(i,p,q) for p,c in enumerate(coeff))%q for i in range(M)]
        old=tuple((a+b)%q for a,b in zip(K,L)) # capture locator 1
        t=sum(old)%M                        # a transcript-adaptive Test context
        for V in range(q) if fake else (K[t],):
            z=1 if V==0 else 2              # a post-Test adaptive newer capture
            new=tuple((z*a+b+c)%q for a,b,c in zip(K,L,R))
            slot=[j for j in range(M) if j!=t][(V+sum(new))%2]
            # The other allowed opening is genuinely post-Test and path-dependent.
            key=(old,t,V,z,new,slot,K[slot])
            out[key]+=1
    return out

def rank(rows,q):
    mat=[[x%q for x in z] for z in rows]; piv=0
    for a in range(len(mat[0])):
        i=next((j for j in range(piv,len(mat)) if mat[j][a]),None)
        if i is None: continue
        mat[i],mat[piv]=mat[piv],mat[i]
        z=pow(mat[piv][a],-1,q); mat[piv]=[z*x%q for x in mat[piv]]
        for j in range(piv+1,len(mat)):
            v=mat[j][a]
            if v: mat[j]=[(x-v*y)%q for x,y in zip(mat[j],mat[piv])]
        piv+=1
    return piv

def independent(f=2,E=3,M=4,s=3,q=5):
    # Raw capture row matrix over all K, full initial masks, and the
    # MDS coefficient *generators* of every boundary/degree slot.
    nvar=(1+f)*M+(E-1)*f*s
    def unit(i): return [int(j==i) for j in range(nvar)]
    def row(epoch,x,label):
        a=[0]*nvar
        a[label]=pow(x,f,q)
        for d in range(f):
            a[M+d*M+label]=pow(x,d,q)
            for j in range(epoch):
                b=(1+f)*M+(j*f+d)*s
                for z in range(s):
                    a[b+z]=(pow(x,d,q)*pow(label,z,q))%q
        return a
    out=0
    for schedule in product(list(combinations(range(1,q),f)),repeat=E):
        base=[row(j,x,k) for j,F in enumerate(schedule) for x in F for k in range(M)]
        for o in range(M):
            P=base+[unit(o)]; r=rank(P,q)
            for T in combinations([i for i in range(M) if i!=o],2):
                assert rank(P+[unit(i) for i in T],q)==r+2
                out+=1
    return out

def root_basis():
    # For f=1..4 over F7, choose f distinct retained roots and an extra.
    q=7
    for f in range(1,5):
        F=set(range(1,f+1)); other=f+1
        for i in F:
            G=(F-{i})|{other}
            from math import prod
            D=[(prod(x-y for y in G)-prod(x-y for y in F))%q for x in sorted(F)]
            assert [bool(v) for v in D]==[x==i for x in sorted(F)]

if __name__=='__main__':
    good=bf(2,False,'test'); fake=bf(2,True,'test')
    assert {k:3*v for k,v in good.items()}==fake
    bad=bf(1,False,'test'); badfake=bf(1,True,'test')
    assert {k:3*v for k,v in bad.items()}!=badfake
    print('Adaptive F3 real/fake transcripts:',len(good),len(fake),'; deficient mask control differs.')
    print('F5 raw capture/opens and two-test rank controls:',independent())
    root_basis()
    print('Root-difference diagonal basis: f=1..4.')
