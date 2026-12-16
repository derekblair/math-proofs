#!/usr/bin/env python3
"""Exact checks for the public Neon defect-one 22-vertex example."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json
from pathlib import Path
D=json.loads(Path(__file__).with_name("graph22.json").read_text())
def edge(u,v): return tuple(sorted((u,v)))
def cycle(C):return [edge(u,v) for u,v in zip(C,C[1:]+C[:1])]
T=list(map(tuple,D["tree"]))
Tset=set(edge(*q) for q in T)
P=D["prescribed"]
S={q for C in P for q in cycle(C)}
V={x for e in T+list(S) for x in e}
E=Tset|S
assert len(V)==22 and len(E)==33 and set(Counter(x for q in E for x in q).values())=={3}
assert all(len(C)==len(set(C))>=3 for C in P+D["cover"])
assert Counter(q for C in P+D["cover"] for q in cycle(C))==dict.fromkeys(E,2)

def connected(adj,start):
    todo=[start]; seen={start}
    for x in todo:
        for y in adj[x]:
            if y not in seen: seen.add(y);todo.append(y)
    return seen

def adj_edges(E):
    adj=defaultdict(list)
    for x,y in E:adj[x].append(y);adj[y].append(x)
    return adj

assert len(Tset)==len(V)-1 and connected(adj_edges(Tset), min(V))==V
assert all(connected(adj_edges(E-set(c)), min(V))==V for c in combinations(E,2))
quotient={v:str(i) for i,C in enumerate(P,1) for v in C}
# Prefix contraction vertices since some original vertices also have number names.
def vert(v):return "P"+quotient[v] if v in quotient else v
Q={edge(vert(a),vert(b)) for a,b in Tset}
assert len(Q)==21 and len({v for e in Q for v in e})==14

def flows(E):
    adj=adj_edges(E)
    root=min(adj)
    order=[root]; parent={root:None}
    for a in order:
        for b in sorted(adj[a]):
            if b not in parent: parent[b]=a; order.append(b)
    assert len(order)==len(adj)
    chords=sorted(set(E)-{edge(a,parent[a]) for a in order[1:]})
    for val in product((1,2,3),repeat=len(chords)):
        demand=dict.fromkeys(order,0); lab=dict(zip(chords,val))
        for (a,b),x in lab.items():demand[a]^=x;demand[b]^=x
        for a in reversed(order[1:]):
            x=demand[a]
            if not x:break
            b=parent[a];lab[edge(a,b)]=x;demand[b]^=x
        else:
            assert demand[root]==0
            yield lab
u,w="b1","1"
used=edge(u,w)
bad=edge("3c","P3")
good=edge(w,"P2")
assert used in Tset and bad in Q and good in Q
none=list(flows(Q)); badflows=list(flows(Q-{bad})); goodflows=list(flows(Q-{good}))
assert not none and not badflows and goodflows
print("vertices",len(V),"edges",len(E),"exact prescribed cover circuits",len(P+D["cover"]))
print("NZ flow counts original/bad-defect/good-defect",len(none),len(badflows),len(goodflows))
# Identify the model's literal quotient flow in bit labels A=1, B=2, C=3.
literal={tuple(sorted((a,b))):x for a,b,x in [
("1","P1",3),("4","P1",1),("5","P1",2),("3c","P2",1),("7c","P2",1),
("8","P3",3),("3b","P3",1),("3c","P3",2),("5","P4",3),("7b","P4",1),("7c","P4",2),
("6","1",3),("6","8",2),("8","5",1),("9","6",1),("9","4",3),
("4","3b",2),("3b","3c",3),("9","7b",2),("7b","7c",3)]}
assert literal in goodflows
receives=defaultdict(int)
for a,b in Tset-{used}:
    x=literal[edge(vert(a),vert(b))]
    receives[a]^=x;receives[b]^=x
# Choose a fixed edge/start at each prescribed cycle. For P2 it is adjacent
# to the defect vertex. Color is a Z2² label 0,1,2,3 (printed 1,2,3,4 in peer).
P2=[["a5","a1","a4"],["b1","b3","b7"],["gc","g8","gb"],["dc","d5","db"]]
def gauge(initial):
    demand=dict.fromkeys(V,0);col=[set() for _ in range(4)]
    for C,label in zip(P2,initial):
        x=label
        for a,b in zip(C,C[1:]+C[:1]):
            e=edge(a,b); demand[a]^=1<<x;demand[b]^=1<<x
            col[x].add(e)
            x^=receives[b]
        assert x==label
    adj=adj_edges(Tset-{used})
    rem=V-{u}
    root=min(rem); order=[root];par={root:None}
    for a in order:
        for b in adj[a]:
            if b not in par:par[b]=a;order.append(b)
    assert set(order)==rem and demand[u]==0
    for a in reversed(order[1:]):
        mask=demand[a]; assert mask.bit_count()==2
        for i in range(4):
            if mask>>i&1:col[i].add(edge(a,par[a]))
        demand[par[a]]^=mask
    assert demand[root]==0
    assert Counter(q for cls in col for q in cls)+Counter(S)==dict.fromkeys(E-{used},2)
    c=col[initial[1]]
    adj=adj_edges(c); assert all(len(n)==2 for n in adj.values())
    if w not in adj:return "unaligned"
    if w not in connected(adj,u):return "split"
    return "chord"
G=Counter(gauge(val) for val in product(range(4),repeat=4))
assert gauge((0,0,1,1))=="split" and gauge((0,0,0,0))=="chord"
assert set(G)=={"unaligned","split","chord"}
print("Gauges for fixed literal defect flow",sorted(G.items()))
