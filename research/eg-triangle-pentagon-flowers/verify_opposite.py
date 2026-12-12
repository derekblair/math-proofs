from itertools import product
from collections import Counter
f=[[0,1,4,5,6,2],[0,2,7,8,9,3],[0,3,10,11,12,1]]
def edges(p):return {tuple(sorted((a,b))) for a,b in zip(p,p[1:]+p[:1])}
def good(fs):
    E=set().union(*map(edges,fs));g={v:set() for e in E for v in e}
    for a,b in E:g[a].add(b);g[b].add(a)
    if max(map(len,g.values()))>3:return False
    turns=[(p[i],tuple(sorted((p[i-1],p[(i+1)%len(p)])))) for p in fs for i in range(len(p))]
    if len(set(turns))<len(turns):return False
    if max(Counter(e for p in fs for e in edges(p)).values())>2:return False
    for i,a in enumerate(fs):
        for b in fs[:i]:
            s=set(a)&set(b)
            if len(s)>2 or (len(s)==2 and tuple(sorted(s)) not in edges(a)&edges(b)):return False
    return g
def cyc(g,n):
    def walk(v,p):
        if len(p)==n:return p[0] in g[v]
        return any(w>p[0] and w not in p and walk(w,p+[w]) for w in g[v])
    return any(walk(v,[v]) for v in g)

def flanks(fs,u,v):
    avail=sorted(set().union(*map(set,fs))-set(fs[0]))
    start=1+max(max(p) for p in fs)
    for mid in product(*(avail+[start+i] for i in range(4))):
        if len(set(mid))==4:yield [u,*mid,v]
def dyadic(g):return any(cyc(g,n) for n in (4,8,16))
count=[0]*4
for p in flanks(f,4,5):
    g=good(f+[p])
    if not g:continue
    count[0]+=1
    if dyadic(g):continue
    count[1]+=1
    for q in flanks(f+[p],5,6):
        h=good(f+[p,q])
        if not h:continue
        count[2]+=1
        if not dyadic(h):count[3]+=1
assert count==[61,14,118,0],count
print(count)
