#!/usr/bin/env python3
"""Exact independent tests of weak (only red-neighbor) domination."""
def cyc(c): return {tuple(sorted((u,v))) for u,v in zip(c,c[1:]+c[:1])}
def adj(N,A):
    out=[0]*N
    for u,v in A:
        out[u]|=1<<v;out[v]|=1<<u
    return out
def no_weak(R,F):
    N=len(R)
    red=cyc(R); green=set().union(*(cyc(c) for c in F))
    assert not red&green
    A,B=adj(N,red),adj(N,green)
    tested=0
    def go(j,last,first,S):
        nonlocal tested
        if j==N:
            if S and not(last and first):
                tested+=1
                assert not all(not(A[v]&S) or B[v]&S for v in range(N))
            return
        go(j+1,False,first,S)
        if not last:go(j+1,True,first or j==0,S|(1<<R[j]))
    go(0,False,False,0)
    return tested
def main():
    cases=0
    for b in range(1,6):
        R=list(range(5*b)); G=[i+j for i in range(0,5*b,5) for j in [0,2,4,1,3]]
        cases+=no_weak(R,[G])
    R=[0,1,2,3,4,5,12,13,14,15,16,6,7,8,9,10,11,17,18,19,20,21]
    F=[(8,0,3,6),(1,10,4,7),(9,2,11,5),(12,18,20,16,17),(15,19,14,21,13)]
    cases+=no_weak(R,F)
    print(f'weak domination exact: six graphs and {cases} nonempty red-stable sets rejected')
if __name__=='__main__': main()
