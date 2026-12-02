from itertools import permutations,product,combinations
P=((0,1),(2,3),(4,5),(6,),(7,))
mats=[]
for A,B in combinations(P,2):
 if len(A)==len(B)==2:mats.append([()]+[(x,)for x in product(A,B)]+[tuple(zip(A,B)),tuple(zip(A,B[::-1]))])
 else:mats.append([()]+[(x,)for x in product(A,B)])
G=[0]*8
out={}
def code(es):return tuple(sorted(tuple(sorted(e)) for e in es))
def normalize(edges):
    vals=[]
    for order in permutations(range(3)):
        for switches in product(range(2),repeat=3):
            maps=[2*order[i]+(j^switches[i]) for i in range(3) for j in range(2)]+[6,7]
            vals.append(code([(maps[u],maps[v])for u,v in edges]))
    return min(vals)
def search(i,left,edges):
    if i==len(mats):
        if not left:
            v=normalize(edges);out[v]=out.get(v,0)+1
        return
    if left<0 or left>sum(len(r[-1]) for r in mats[i:]):return
    for Q in mats[i]:
        if len(Q)>left:continue
        added=[]
        for u,v in Q:
            if any(G[w]&G[v] for w in range(8) if (G[u]>>w)&1):break
            G[u]^=1<<v;G[v]^=1<<u;added.append((u,v))
        else:search(i+1,left-len(Q),edges+list(Q))
        for u,v in added:G[u]^=1<<v;G[v]^=1<<u
search(0,11,[])
print('shapes',len(out),'labeled',sum(out.values()))
for T,x in sorted(out.items()):
 print(x,''.join(str(u)+str(v)+','for u,v in T))
