#!/usr/bin/env python3
"""Traverse exact optimal-connector moves at count 682, preserving both facets."""
import json
import sys
from collections import Counter,deque
from pathlib import Path
from check_controls import local_graph

def all_optimal(A,B):
    L=[x for x in range(128) if x.bit_count()%2==0]
    Z=set(range(128))-set(L)
    adj={x:tuple(x^(1<<i) for i in range(7) if (A[x]&B[x])>>i&1) for x in L}
    rmate={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in rmate or augment(rmate[y],seen):
                rmate[y]=x
                return True
        return False
    for x in L:augment(x,set())
    R=sorted(rmate)
    rid={y:i for i,y in enumerate(R)}
    lidx={rmate[y]:i for i,y in enumerate(R)}
    forced0=set()
    forced1=set()
    imp=[set() for _ in R]
    rev=[set() for _ in R]
    for x in L:
        for y in adj[x]:
            if x not in lidx:
                assert y in rid
                forced0.add(rid[y])
            elif y not in rid:
                forced1.add(lidx[x])
            else:
                u,v=lidx[x],rid[y]
                imp[v].add(u)
                rev[u].add(v)
    U=set(range(128))-set(R)-set(lidx)
    def force(F,G,x,q):
        todo=[x]
        while todo:
            v=todo.pop()
            if v in G:return False
            if v in F:continue
            F.add(v)
            todo.extend(q[v]-F)
        return True
    zero=set()
    one=set()
    for x in sorted(forced0):assert force(zero,one,x,rev)
    for x in sorted(forced1):assert force(one,zero,x,imp)
    def gen(P,Q):
        if len(P)+len(Q)==len(R):
            yield U|{R[i] for i in P}|{rmate[R[i]] for i in Q}
            return
        index=next(i for i in range(len(R)) if i not in P and i not in Q)
        X=P.copy();Y=Q.copy()
        if force(X,Y,index,imp):yield from gen(X,Y)
        X=P.copy();Y=Q.copy()
        if force(Y,X,index,rev):yield from gen(X,Y)
    return 128-len(R),gen(one,zero)

def facets(S,d):
    mask=(1<<d)-1
    def compress(x):return (x&mask)|((x>>(d+1))<<d)
    both=[[],[]];current=set()
    for x,y in S:
        if (x^y)==1<<d:current.add(compress(x))
        else:both[x>>d&1].append((compress(x),compress(y)))
    return both,current

def assemble(both,C,d):
    mask=(1<<d)-1
    def expand(x,b):return (x&mask)|((x>>d)<<(d+1))|(b<<d)
    return frozenset({*((expand(x,b),expand(y,b)) for b in (0,1) for x,y in both[b]),
                      *((expand(x,0),expand(x,1)) for x in C)})
def main():
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 2000
    S=[frozenset(map(tuple,a)) for p in ('sources.json','type-b-sources.json','gauge-extra.json')
       for a in json.loads(Path(p).read_text())]
    E,Q=local_graph(8)
    V=set(E)
    seen=set(S)
    todo=deque(S)
    ever=0
    histogram=Counter()
    links=0
    while todo and len(seen)<cap:
        s=todo.popleft()
        ever+=1
        h=Counter(len(z&s) for z in Q)
        histogram[h[0]+h[2]]+=1
        for d in range(8):
            both,current=facets(s,d)
            assert len(both[0])+len(both[1])+len(current)==682
            A=[]
            for T in both:
                m=[0]*128
                for x,y in T:m[x]|=x^y;m[y]|=x^y
                A.append(m)
            k,Cs=all_optimal(*A)
            assert k>=len(current)
            for C in Cs:
                assert len(C)==k
                T=assemble(both,C,d)
                if T==s:continue
                links+=1
                assert len(T)>=682 and T<=V and all(not(q<=T) for q in Q)
                if len(T)>682:
                    Path('WALK-683.json').write_text(json.dumps(sorted(T)))
                    print('LITERAL WITNESS',len(T),'after',ever,'vertices',flush=True)
                    return
                if T not in seen:
                    seen.add(T);todo.append(T)
    print('processed',ever,'seen',len(seen),'todo',len(todo),'links',links,'defects',sorted(histogram.items()),flush=True)
    Path('walk-states.json').write_text(json.dumps(sorted(sorted(s) for s in seen)))
if __name__=='__main__':main()
