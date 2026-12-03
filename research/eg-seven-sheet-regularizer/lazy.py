#!/usr/bin/env python3
"""Constraint generation for a synthetic graph search; witness-checked cuts."""
import argparse
import json
from itertools import combinations
from pathlib import Path
import re
from subprocess import check_output,TimeoutExpired
from random import Random
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix

S=7;N=34
dyadic=(4,8,16,32)
L=(1,1,2,2,1,29);V=(0,0,0,1,1,3)

def norm(t):
    a,b,g=t
    return (a,b,g) if a<b else (b,a,(-g)%S)

def base_edges():
    Q=[];next_vertex=4
    for (a,b),l,g in zip(combinations(range(4),2),L,V):
        p=[a,*range(next_vertex,next_vertex+l-1),b]
        Q.extend((u,v,g if i==l-1 else 0) for i,(u,v) in enumerate(zip(p,p[1:])))
        next_vertex+=l-1
    assert next_vertex==N
    return Q

def actual(Q):
    G={}
    for j,(a,b,g) in enumerate(Q):
        for k in range(S):
            t=tuple(sorted((S*a+k,S*b+(k+g)%S)))
            assert t not in G
            G[t]=j
    return G

def check(it,edges,limit,timeout,kmax=32):
    A=actual(base_edges());B=actual(edges)
    assert not A.keys()&B.keys()
    data=''.join(f'{a} {b} {g}\n' for a,b,g in edges)
    found=[]
    for k in dyadic:
        if k>kmax:break
        try:
            out=check_output(["./mitm",str(k),str(limit)],input=data,text=True,timeout=timeout)
        except TimeoutExpired:
            print("timeout",it,k,flush=True)
            return None
        rows=out.splitlines()
        assert rows[-1].split()[0] in ("EXHAUSTED","LIMIT")
        for line in rows[:-1]:
            _,m,_,*Q=line.split()
            Q=list(map(int,Q))
            assert len(Q)==len(set(Q))==k,(it,k,line)
            tags=set()
            for u,v in zip(Q,Q[1:]+Q[:1]):
                e=tuple(sorted((u,v)))
                if e in A:continue
                tags.add(B[e])
            assert sum(1<<j for j in tags)==int(m)
            assert tags,"cycle using only immutable edges"
            found.append((k,tuple(sorted(edges[j] for j in tags)),Q))
        assert int(rows[-1].split()[1])==len(rows)-1
    return found

def load_seed():
    a=Path("verify.cc").read_text().split("int matchings")[1].split("constexpr")[0]
    return [norm(tuple(map(int,re.findall(r"\d+",x)))) for x in re.findall(r"\{([^{}]+)\}",a)]

def run(args):
    pool=[(a,b,g) for a,b in combinations(range(4,N),2) for g in range(S)]
    blocked={norm(z) for z in base_edges()}
    if args.fixed:
        pairs={(a,b) for a,b,g in load_seed()}
        pool=[(a,b,g) for a,b,g in pool if (a,b) in pairs]
    pool=[z for z in pool if z not in blocked]
    labels={t:i for i,t in enumerate(pool)}
    x=[];y=[];lo=[];hi=[]
    def add(u,l,h):
        for j in u:x.append(len(lo));y.append(j)
        lo.append(l);hi.append(h)
    for v in range(4,N):add((j for j,(a,b,g)in enumerate(pool) if v in (a,b)),1,1)
    cuts=set();rng=Random(args.seed)
    if args.warm:
        A=actual(base_edges())
        for row in open(args.warm):
            k,S0,C=json.loads(row)
            T=tuple(sorted(tuple(t) for t in S0))
            if any(t not in labels for t in T):continue
            assert k in dyadic and len(C)==len(set(C))==k and T
            B=actual(T)
            assert not A.keys()&B.keys()
            actual_used=set()
            for u,v in zip(C,C[1:]+C[:1]):
                key=tuple(sorted((u,v)))
                if key not in A:actual_used.add(T[B[key]])
            assert actual_used==set(T)
            if T not in cuts:
                cuts.add(T);add([labels[t]for t in T],0,len(T)-1)
        print("validated warm cuts",len(cuts),flush=True)
    mode=load_seed();recent=mode
    limit=args.limit
    for i in range(args.rounds):
        Q=recent
        if i or args.warm:
            A=coo_matrix((np.ones(len(x)),(x,y)),shape=(len(lo),len(pool))).tocsr()
            pin=set(mode) if i%3 else set()
            obj=[rng.random()-(0.9 if z in pin else 0.0) for z in pool]
            sol=milp(obj,integrality=np.ones(len(pool)),bounds=Bounds(0,1),
                     constraints=LinearConstraint(A,lo,hi),
                     options={"time_limit":args.time})
            if sol.x is None:
                print("no proposed candidate",sol.message,flush=True);break
            Q=[z for z,w in zip(pool,sol.x) if w>.5]
            assert len(Q)==15 and len(set(k for a,b,g in Q for k in (a,b)))==30
            assert not any(set(C)<=set(Q) for C in cuts)
        bad=check(i,Q,limit,args.timeout,args.kmax)
        if bad is None:break
        if not bad:
            print("EXACT HIT",args.kmax,Q,flush=True);return
        cnt=[sum(k==v for k,_,_ in bad)for v in dyadic]
        short=min(map(lambda p:len(p[1]),bad))
        print(i,cnt,"min support",short,"already cut",len(cuts),flush=True)
        for k,T,C in bad:
            if T not in cuts:
                cuts.add(T);add([labels[t]for t in T],0,len(T)-1)
                if args.witnesses:
                    with open(args.witnesses,"a")as f:
                        f.write(json.dumps([k,T,C],separators=(",",":"))+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--seed",type=int,default=15)
    p.add_argument("--time",type=int,default=10)
    p.add_argument("--timeout",type=int,default=20)
    p.add_argument("--limit",type=int,default=100)
    p.add_argument("--kmax",type=int,default=32)
    p.add_argument("--rounds",type=int,default=80)
    p.add_argument("--fixed",action="store_true")
    p.add_argument("--witnesses")
    p.add_argument("--warm")
    run(p.parse_args())
