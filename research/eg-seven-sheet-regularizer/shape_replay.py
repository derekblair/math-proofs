#!/usr/bin/env python3
"""Independent exact finite matching replay for the smaller capped starters."""
from itertools import combinations
from pathlib import Path
from sys import argv
import json

def graph(weights,gains,extra):
    ans={}
    def join(a,b,g,tag):
        for i in range(7):
            e=tuple(sorted((7*a+i,7*b+(i+g)%7)))
            assert e not in ans and e[0]!=e[1]
            ans[e]=tag
    nxt=4
    for (a,b),w,g in zip(combinations(range(4),2),weights,[0,0,0]+gains):
        p=[a,*range(nxt,nxt+w-1),b]
        for j,(u,v)in enumerate(zip(p,p[1:])):join(u,v,g if j==w-1 else 0,None)
        nxt+=w-1
    for a,b,g in extra:join(a,b,g,(a,b,g))
    return ans

def validate(rows,w,g):
    N=sum(w)-2
    for k,ss,C in rows:
        S=tuple(sorted(tuple(e)for e in ss))
        assert len({u for a,b,_ in S for u in (a,b)})==2*len(S)
        assert all(4<=a<b<N and 0<=d<7 for a,b,d in S)
        A=graph(w,g,S)
        assert k in (4,8,16,32) and len(C)==len(set(C))==k
        assert all(0<=u<7*N for u in C)
        z={A[tuple(sorted((a,b)))]for a,b in zip(C,C[1:]+C[:1])}
        assert z-{None}==set(S)
        yield S

def solve(w,g,unary,binary,larger,checked_triples=(),prefix=()):
    n=sum(w)-2
    imm=graph(w,g,())
    dis={x[0]for x in validate(unary,w,g) if len(x)==1}
    assert len(dis)==len(unary)
    E=[(a,b,d)for a,b in combinations(range(4,n),2)for d in range(7)
       if (a,b,d) not in dis and tuple(sorted((7*a,7*b+d))) not in imm]
    idx={e:j for j,e in enumerate(E)}
    inc=[0]*n
    for j,(a,b,_)in enumerate(E):
        inc[a]|=1<<j;inc[b]|=1<<j
    bad=[inc[a]|inc[b]for a,b,_ in E]
    for row in open(binary):
        a,b,x,c,d,y,k=map(int,row.split())
        assert k in (4,8,16,32) and len({a,b,c,d})==4
        i=idx[a,b,x];j=idx[c,d,y]
        bad[i]|=1<<j;bad[j]|=1<<i
    sup=list(validate(larger,w,g)) + list(checked_triples)
    C=[[] for _ in E]
    for j,t in enumerate(sup):
        u=[idx[e]for e in t];m=sum(1<<i for i in u)
        for i in u:C[i].append((m,j))
    calls=0;why=set()
    def go(chosen,avail,open_set):
        nonlocal calls
        calls+=1
        if not open_set:return True
        u=next((v for v in prefix if v in open_set),None)
        if u is None:u=min(open_set,key=lambda v:(avail&inc[v]).bit_count())
        B=avail&inc[u]
        while B:
            bit=B&-B;B-=bit
            i=bit.bit_length()-1;todo=avail&~bad[i];now=chosen|bit
            for m,q in C[i]:
                miss=m&~now
                if not miss:why.add(q);break
                if todo&miss==miss and miss&(miss-1)==0:
                    why.add(q);todo&=~miss
            else:
                a,b,_=E[i]
                if go(now,todo,open_set-{a,b}):return True
        return False
    result=go(0,(1<<len(E))-1,set(range(4,n)))
    return result,calls,why

def read(p):return [json.loads(x)for x in Path(p).read_text().splitlines()]

if __name__=="__main__":
    w,g=read(argv[1])[int(argv[2])]
    D=Path(argv[3])
    big=read(D/'higher.jsonl')if (D/'higher.jsonl').is_file() else []
    small=read(D/'unary.jsonl')
    ok,nn,why=solve(w,g,small,D/'binary.txt',big)
    assert not ok
    print(argv[2],len(big),len(why),nn,flush=True)
    if len(argv)>4:
        cropped=[r for i,r in enumerate(big)if i in why]
        Path(argv[4]).write_text("".join(json.dumps(r,separators=(",",":"))+"\n"for r in cropped))
        ok,nn,why=solve(w,g,small,D/'binary.txt',cropped)
        assert not ok
