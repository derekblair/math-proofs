#!/usr/bin/env python3
"""Seek a non-odd 682-edge graph by exchanging an optimal facet connector."""
import json
from collections import Counter,deque
from pathlib import Path
from check_controls import local_graph

def extreme(A,B,start_parity):
    N=len(A)
    L=[x for x in range(N) if x.bit_count()%2==start_parity]
    Lset=set(L)
    I=[A[x]&B[x] for x in range(N)]
    adj={x:[x^(1<<i) for i in range(7) if I[x]>>i&1] for x in L}
    partner={}
    def aug(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in partner or aug(partner[y],seen):
                partner[y]=x
                return True
        return False
    for x in L:aug(x,set())
    mate={x:y for y,x in partner.items()}
    reach=set(L)-set(mate)
    todo=deque(reach)
    while todo:
        x=todo.popleft()
        for y in adj[x]:
            if mate.get(x)==y or y in reach:continue
            assert y in partner
            reach.add(y)
            z=partner[y]
            if z not in reach:reach.add(z);todo.append(z)
    independent=(Lset&reach)|((set(range(N))-Lset)-reach)
    assert len(independent)==N-len(mate)
    assert all(y not in independent for x in independent&Lset for y in adj[x])
    return independent

S=[set(map(tuple,z)) for p in ('sources.json','type-b-sources.json','gauge-extra.json')
   for z in json.loads(Path(p).read_text())]
E,Q=local_graph(8)
n=0
for sn,s in enumerate(S):
    for d in range(8):
        both=[[],[]];old=set()
        def compress(x):return (x&((1<<d)-1))|((x>>(d+1))<<d)
        def expand(x,b):return (x&((1<<d)-1))|((x>>d)<<(d+1))|(b<<d)
        for x,y in s:
            if (x^y)==1<<d:old.add(compress(x))
            else:both[x>>d&1].append((compress(x),compress(y)))
        AM=[]
        for T in both:
            a=[0]*128
            for x,y in T:a[x]|=x^y;a[y]|=x^y
            AM.append(a)
        for k in (0,1):
            C=extreme(*AM,k)
            if C!=old:
                T={*((expand(x,b),expand(y,b)) for b in (0,1) for x,y in both[b]),
                   *((expand(x,0),expand(x,1)) for x in C)}
                assert len(T)==682 and T<=set(E)
                H=Counter(len(q&T) for q in Q)
                assert H.get(4,0)==0 and H.get(0,0)+H.get(2,0)>0
                Path('NONODD-682.json').write_text(json.dumps(sorted(T)))
                print('LITERAL NON-ODD WITNESS',sn,d,k,dict(H),flush=True)
                raise SystemExit(0)
        n+=1
print('unique optimum connector in',n,'gauge seed facet decompositions')
