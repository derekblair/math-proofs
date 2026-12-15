from itertools import product
V=range(7)
edges=((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,6),(4,6))
adj={v:{b for a,b in edges if a==v}|{a for a,b in edges if b==v} for v in V}
ports=(2,5,6)
def lengths(u,v,used=()):
    if u==v:return {0}
    return {c+1 for w in adj[u] if w not in (*used,u) for c in lengths(w,v,(*used,u))}
D={(i,j):lengths(ports[i],ports[j]) for i in range(3) for j in range(i+1,3)}
assert D=={(0,1):set(range(3,7)), (0,2):set(range(2,7)), (1,2):set(range(2,7))}
remaining=[]
for s in range(1,4):
    for k in range(4-s):
        for mins in product((2,3),repeat=s):
            lo=3+k+sum(mins)
            hi=3+2*k+6*s
            if not any(lo<=b<=hi for b in (8,16)):remaining.append((s,k,mins,lo,hi))
assert remaining==[(2,0,(3,3),9,15)]
print('supermark port paths', sorted((p,sorted(q)) for p,q in D.items()))
print('only residual triangle interval',remaining[0])
