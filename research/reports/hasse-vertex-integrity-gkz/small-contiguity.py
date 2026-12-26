#!/usr/bin/env python3
"""Toy exact specialized Euler/toric lift: no direct summation in its advances."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

# A with one degree-two family, two gaps and slack for each gap.
A=((1,2,0),(1,1,1),(1,0,2),(0,1,0),(0,0,1))
add=lambda b,c:tuple(x+y for x,y in zip(b,c))
sub=lambda b,c:tuple(x-y for x,y in zip(b,c))
zero=(0,0,0)

def layers(B):
    G={zero};before={zero}
    for i in range(B):
        before=G
        G=G|{add(a,b) for a,b in product(G,A)}
    return tuple(sorted(before)),tuple(sorted(G))

def solve(rows, N, read):
    pivots={}
    for s,b in rows:
        row={i:F(v) for i,v in s.items() if v}
        b=F(b)
        while row:
            z=min(row)
            if z not in pivots:
                f=row[z];pivots[z]=({i:c/f for i,c in row.items()},b/f)
                break
            earlier,r=pivots[z]
            w=row[z]
            for i,v in earlier.items():
                delta=row.get(i,F(0))-v*w
                if delta:row[i]=delta
                else:row.pop(i,None)
            b-=r*w
        else:
            assert not b
    complete={}
    for i in reversed(range(N)):
        if i not in pivots:
            complete[i]=(F(0),{i:F(1)})
            continue
        row,b=pivots[i];form={}
        for j,k in row.items():
            if j==i:continue
            c,h=complete[j];b-=k*c
            for g,y in h.items():
                s=form.get(g,F(0))-k*y
                if s:form[g]=s
                else:form.pop(g,None)
        complete[i]=(b,form)
    assert all(not complete[i][1] for i in read), "Some requested coordinates are not forced"
    return {i:complete[i][0] for i in read}

def transport(old, beta, direction, x, below, columns):
    # Collapse toric derivative equalities by identifying gamma=A*alpha.
    # Differentiate each Euler equation through each lower row gamma.
    U={g:i for i,g in enumerate(columns)}
    rows=[]
    for g in below:
        for k,b in enumerate(beta):
            row={U[g]:g[k]-b}
            for j,a in enumerate(A):
                q=U[add(g,a)]
                row[q]=row.get(q,0)+a[k]*x[j]
            rows.append((row,0))
    # The shift identity at the source derivatives forces these values.
    for g,v in old.items():
        rows.append(({U[add(g,A[direction])]:1},v))
    out=solve(rows,len(columns),[U[g] for g in below])
    return {g:out[U[g]] for g in below}

def direct(beta,x):
    n,b,c=beta
    if min(beta)<0:return F(0)
    f=F(0)
    for u in range(n+1):
        for v in range(n-u+1):
            w=n-u-v
            left=b-2*u-v;right=c-v-2*w
            if min(left,right)<0:continue
            z=F(1)
            for m,xx in zip((u,v,w,left,right),x):
                z*=F(xx**m,factorial(m))
            f+=z
    return f

def main():
    lower,columns=layers(4)
    rng=Random(1871029)
    done=pts=0
    for f in range(12):
        x=[rng.randrange(1,8) for _ in A]
        path=[0]*rng.randrange(2,4)+[1]*rng.randrange(0,3)+[2]*rng.randrange(1,3)+[3]*rng.randrange(1,4)+[4]*rng.randrange(1,4)
        rng.shuffle(path)
        b=zero;state={g:F(g==zero) for g in lower}
        for j in path:
            b=add(b,A[j]);state=transport(state,b,j,x,lower,columns)
            for g,v in state.items():
                assert v==direct(sub(b,g),x),(b,g,j,x,v,direct(sub(b,g),x))
                pts+=1
            done+=1
    print("quadratic configuration:",len(A),"columns;",len(lower),"checked derivative images;",done,"exact integer shifts;",pts,"point checks")

if __name__=="__main__":main()
