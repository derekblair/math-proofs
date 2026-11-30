"""Independent physical-colouring and cut audit of the replay fixtures."""
from itertools import product,combinations
from collections import deque
import json,sys

E=list(combinations(range(5),2))
def span(hue):
    B={0}
    for (a,b),c in zip(E,hue):
        col=((c<<(2*a))^(c<<(2*b)))&255
        B |= {x^col for x in B}
    return len(B)

def expanded(R):
    # Internal artificial labels start above all original geometry branch labels.
    E={i:[] for i in range(20)}
    rare=[]
    def connect(u,v):E[u].append(v);E[v].append(u)
    def newid():i=len(E);E[i]=[];return i
    for a,b,w in R["edges"]:
        p=a
        for bit in w:
            q=newid();v=newid();connect(p,q);connect(q,v);p=q
            if bit=='1':rare.append(v)
        connect(p,b)
    return E,rare,connect,newid

def good(M):
    E,rare,connect,nid=expanded(M)
    colors={}
    shades=(1,2,3)
    def branch(r,p,c):
        kids=[x for x in E[r] if x!=p]
        if not kids:
            colors[r]=c;yield None;return
        a,b=kids
        for h in shades:
            if c==h:continue
            for _ in branch(a,r,h):
                yield from branch(b,r,c^h)
    root=E[10][0];count=success=0
    for _ in branch(root,10,1):
        count+=1
        v=0
        for r in rare:v^=colors[r]
        allowed={"literal":{2,3},"rare_minor":{1,2,3},"rare_major":{0,2,3}}[M["rare_control"]]
        if v in allowed and span([colors[j] for j in range(10)])==256:success+=1
    return count,success

def cut(M):
    G,rare,connect,nid=expanded(M)
    other=nid(); target=nid()
    # Expand every control to its binary labels. Nonrare ordinary offshoots go to 'other'.
    V=list(G)
    for leaf in V:
        if len(G[leaf])!=1 or leaf in (other,target):continue
        if leaf<10:
            connect(leaf,other);connect(leaf,other)
        elif leaf==10:
            typ=M["rare_control"]
            if typ=="literal":connect(leaf,target);connect(leaf,other)
            else:
                a=target if typ=="rare_major" else other
                b=other if a==target else target
                q=nid();connect(leaf,a);connect(leaf,q);connect(q,a);connect(q,b)
        else:
            p=G[leaf][0]
            G[p].remove(leaf);G[leaf].remove(p)
            connect(p,target if leaf in rare else other)
    W={u:{v:G[u].count(v) for v in set(G[u])} for u in G}
    f=0
    while True:
        prev={target:None};Q=deque([target])
        while Q and other not in prev:
            u=Q.popleft()
            for v,n in W[u].items():
                if n>0 and v not in prev:prev[v]=u;Q.append(v)
        if other not in prev: return f
        f+=1;v=other
        while v!=target:
            u=prev[v];W[u][v]-=1;W[v][u]=W[v].get(u,0)+1;v=u

for fname in sys.argv[1:]:
    M=json.load(open(fname))
    print(fname,*good(M),cut(M))
