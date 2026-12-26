#!/usr/bin/env python3
"""Exact comparisons to literal original-variable rank; no share data accepted."""
from itertools import combinations, product
from random import Random
from batch_forest import Audit,literal

def main():
    p=7; site=[1,2,3]
    D=[set(),set()]; E=[(1,0,{0})]; A=Audit(2,p,site,D,E)
    left=(0,None,0);right=(1,None,1)
    assert all(A.query([m]) for m in [left,right])
    assert not A.query([left,right]) and not literal(2,p,site,D,E,[left,right])
    rng=Random(250513)
    n_profiles=n_batches=n_baseline_private=n_joint_safe=0
    pair_checks={}
    for p in (5,7,11,17):
        site=list(range(1,min(7,p)))
        for k in range(2,min(5,len(site))+1):
            for n in range(1,10):
                for trial in range(7):
                    def within():
                        z=rng.randrange(min(k,len(site))+1)
                        if trial%2==0:z=min(z,1)
                        return set(rng.sample(range(len(site)),z))
                    perm=rng.sample(range(n),n)
                    D=[within() for _ in range(n)]
                    E=[(perm[rng.randrange(v)],perm[v],within()) for v in range(1,n)
                        if rng.randrange(5)]
                    E=[(w,u,Q) if rng.randrange(2) else (u,w,Q) for u,w,Q in E]
                    A=Audit(k,p,site,D,E)
                    assert A.private==literal(k,p,site,D,E,[])
                    n_profiles+=1; n_baseline_private+=A.private
                    domain=[(u,None,i) for u in range(n) for i in range(len(site))]+[
                        (u,v,i) for u,v,_ in E for i in range(len(site))]
                    for q in range(9):
                        B=[rng.choice(domain) for _ in range(q)]
                        if B and rng.randrange(2): B.append(B[0])
                        expected=literal(k,p,site,D,E,B)
                        answer=A.query(B)
                        assert answer==expected,(p,k,n,D,E,B,answer,expected)
                        n_batches+=1; n_joint_safe+=answer
    print('profiles',n_profiles,'private baselines',n_baseline_private,'joint batch checks',n_batches,'safe batches',n_joint_safe)
    p=7;k=3;site=[1,2,3,4]; n=1536
    for name,f in [('path',lambda u:u-1),('star',lambda u:0),('binary',lambda u:(u-1)//2)]:
        E=[(u,f(u),{0,1}) for u in range(1,n)]
        A=Audit(k,p,site,[set() for _ in range(n)],E)
        assert A.private
        h=0
        for i in range(140):
            u=rng.randrange(n);v=rng.randrange(n);w=rng.randrange(n)
            B=[(u,None,0),(v,None,1),(w,None,0),(u or 1,f(u or 1),2)]
            assert A.query(B)
            h+=1
            assert not A.query(B+[(w,None,2)])
            h+=1
        print(name,n,'epochs',h,'exact controls')
if __name__=='__main__':main()
