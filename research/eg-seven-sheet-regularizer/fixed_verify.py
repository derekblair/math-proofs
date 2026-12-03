#!/usr/bin/env python3
"""Exact finite proof checker for one fixed pairing, independent of MILP."""
from itertools import combinations
from pathlib import Path
import os
import json,re,sys

N=34
S=7
L=(1,1,2,2,1,29)
V=(0,0,0,1,1,int(os.getenv("EG_LAST_GAIN","3")))

def normalize(a,b,g):
    return (a,b,g) if a<b else (b,a,(-g)%S)

def pairing():
    p=Path(__file__).with_name("verify.cc").read_text().split("int matchings")[1].split("constexpr")[0]
    v=[normalize(*map(int,re.findall(r"\d+",q))) for q in re.findall(r"\{([^{}]+)\}",p)]
    a=sorted((i,j)for i,j,_ in v)
    assert len(a)==15 and {i for t in a for i in t}==set(range(4,N))
    return a

def base():
    ans=[];i=4
    for (a,b),l,g in zip(combinations(range(4),2),L,V):
        p=[a,*range(i,i+l-1),b]
        ans.extend((u,v,g if k==l-1 else 0)for k,(u,v) in enumerate(zip(p,p[1:])))
        i+=l-1
    assert i==N
    return ans

def graph(rows):
    E={}
    for a,b,g in rows:
        for k in range(S):
            edge=tuple(sorted((a*S+k,b*S+(k+g)%S)))
            assert edge not in E and edge[0]!=edge[1]
            E[edge]=(a,b,g)
    return E

def proof(rows):
    pairs=pairing()
    A=graph(base())
    forbidden={normalize(*t)for t in base()}
    domains={j:{g for g in range(S)if (a,b,g) not in forbidden}
             for j,(a,b)in enumerate(pairs)}
    clauses=[]
    for k,support,cycle in rows:
        assert k in (4,8,16,32) and len(cycle)==len(set(cycle))==k
        assert all(0<=u<N*S for u in cycle)
        support={tuple(d)for d in support}
        C=graph(support)
        assert not A.keys()&C.keys()
        actual=set()
        for u,v in zip(cycle,cycle[1:]+cycle[:1]):
            p=tuple(sorted((u,v)))
            if p not in A:actual.add(C[p])
        assert actual==support and support
        clause=tuple((pairs.index((a,b)),g)for a,b,g in sorted(support))
        assert len({t[0]for t in clause})==len(clause)
        clauses.append(clause)
    calls=0
    derived=set()
    def decide(D):
        nonlocal calls
        calls+=1
        done=False
        while not done:
            done=True
            for j,cs in enumerate(clauses):
                rel=[]
                for v,a in cs:
                    if a not in D[v]:break
                    if len(D[v])>1:rel.append((v,a))
                else:
                    if not rel:derived.add(j);return False
                    if len(rel)==1:
                        v,a=rel[0];D[v].remove(a);done=False
                        derived.add(j)
        n=min((v for v in D if len(D[v])>1),key=lambda v:(len(D[v]),v),default=None)
        if n is None:return True
        for a in sorted(D[n]):
            copy={i:V.copy()for i,V in D.items()}
            copy[n]={a}
            if decide(copy):return True
        return False
    feasible=decide(domains)
    return feasible,calls,derived


if __name__=="__main__":
    src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("fixed_witnesses.jsonl")
    rows=[json.loads(s)for s in src.read_text().splitlines()]
    feasible,n,why=proof(rows)
    assert not feasible
    print(len(rows),n,len(why))
    if len(sys.argv)>2:
        keep=[v for i,v in enumerate(rows) if i in why]
        dest=Path(sys.argv[2])
        dest.write_text("".join(json.dumps(v,separators=(",",":"))+"\n" for v in keep))
        feasible,n,why=proof(keep)
        assert not feasible
        print("minimized replay",len(keep),n,len(why))
