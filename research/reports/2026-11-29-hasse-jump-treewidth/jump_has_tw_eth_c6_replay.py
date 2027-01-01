from itertools import combinations, product

def acyclic(n, ar):
    outs=[[] for _ in range(n)]
    deg=[0]*n
    for a,b in ar:
        outs[a].append(b)
        deg[b]+=1
    stack=[v for v in range(n) if not deg[v]]
    seen=0
    while stack:
        a=stack.pop(); seen+=1
        for b in outs[a]:
            deg[b]-=1
            if not deg[b]: stack.append(b)
    return seen==n

def maximum_acyclic_subset(n, ar):
    return max(len(s) for k in range(n+1) for s in combinations(range(n),k)
               if acyclic(n,[(a,b) for a,b in ar if a in s and b in s]))

def unweighted_c6_poset(n, arcs):
    # Bipartite sides indexed separately: original labels 0..n−1,
    # each arc gadget gets two new vertices on either side.
    adj=[{v} for v in range(n)]
    for i,(u,v) in enumerate(arcs):
        A,C=n+2*i,n+2*i
        B,D=A+1,C+1
        adj[u].update({C,v})
        adj.append({C,D})
        adj.append({D,v})
    return adj

def max_acyclic_matching(adj):
    # Select matching edge x--y: y's owner is x. Alternating cycle iff two
    # matched min vertices can cycle using forward neighbor and reverse match.
    n=len(adj); owner=[-1]*n; selected=[]
    vertices=sorted(range(n),key=lambda x:len(adj[x]))
    best=0
    def sweep(i):
        nonlocal best
        if len(selected)+n-i<=best: return
        if i==n:
            best=len(selected)
            return
        a=vertices[i]
        for b in adj[a]:
            if owner[b]>=0: continue
            owner[b]=a
            selected.append(a)
            graph=[(x,owner[y]) for x in selected for y in adj[x]
                   if owner[y]>=0 and owner[y]!=x]
            if acyclic(n,graph): sweep(i+1)
            selected.pop(); owner[b]=-1
        sweep(i+1)
    sweep(0)
    return best

def validate(n,ar):
    m=max_acyclic_matching(unweighted_c6_poset(n,ar))
    assert m==2*len(ar)+maximum_acyclic_subset(n,ar),(n,ar,m)

if __name__=='__main__':
    # All tiny directed graphs on 2 or 3 vertices, including bidirected arcs.
    cases=0
    for n in range(2,4):
        opts=[(u,v) for u in range(n) for v in range(n) if u!=v]
        for bits in product([0,1],repeat=len(opts)):
            validate(n,[p for b,p in zip(bits,opts) if b]); cases+=1
    # Bidirected 4-cycle and a forward/backward-linked pair of cycles.
    validate(4,[(i,j) for i in range(4) for j in ((i+1)%4,(i-1)%4)])
    validate(4,[(0,1),(1,0),(1,2),(2,3),(3,2)])
    print(cases+2,'directed graphs checked by exhaustive matching and subset search')
