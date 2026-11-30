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


def candidates(fs,u,v,L,parent):
    avail=sorted(set().union(*map(set,fs))-set(parent))
    start=1+max(max(p) for p in fs)
    for mid in product(*(avail+[start+i] for i in range(L-2))):
        if len(set(mid))!=len(mid):continue
        p=[u,*mid,v]
        h=good(fs+[p])
        if h:yield p,any(cyc(h,n) for n in (4,8,16))
def boundary(fs):
    c=Counter(e for p in fs for e in edges(p))
    for f in fs:
        for j,u in enumerate(f):
            v=f[(j+1)%len(f)]
            if c[tuple(sorted((u,v)))]==1:yield f,j,u,v
def bc(fs,u,v,L,parent):
    models=list(candidates(fs,u,v,L,parent))
    return len(models),sum(not yes for p,yes in models)

base=[[0,1,4,5,2],[0,2,7,8,9,3],[0,3,10,11,12,1]]
for u,v,expected in [(1,4,9),(4,5,15),(5,2,5)]:
    cs=list(candidates(base,u,v,6,base[0]))
    assert len(cs)==expected
    [p]=[p for p,yes in cs if not yes];base.append(p)
offsets=Counter()
for f,j,u,v in boundary(base):
    idx=next(i for i,w in enumerate(f) if w in base[0] and f[(i+1)%6] in base[0])
    offset=(j-idx)%6;offsets[offset]+=1
    assert bc(base,u,v,3,f)==(1,0)
    assert bc(base,u,v,5,f)==((23,0) if offset==3 else (7,0))
    assert bc(base,u,v,6,f)==((85,1) if offset==3 else (17,0))
assert offsets=={2:5,3:5,4:5}
print('pentagon: 9/1,15/1,5/1; 15 outer edges audited')

triStats={}
for p,q,L in [(5,5,5),(5,5,6),(5,6,6),(6,6,6)]:
    fs=[[0,1,2],[0,2,*range(4,4+p-3),3],
        [0,3,*range(4+p-3,4+p-3+q-3),1]]
    models=list(candidates(fs,1,2,L,fs[0]))
    surviving=[p for p,yes in models if not yes]
    triStats[(p,q,L)]=(len(models),len(surviving))
    if (p,q,L)!=(6,6,6):assert not surviving
    else:
        [w]=surviving;fs.append(w)
        bs=list(boundary(fs));assert len(bs)==9
        for f,j,u,v in bs:assert bc(fs,u,v,3,f)==(1,0)
print('triangle:',triStats,'; all 9 outer triangle extensions closed')
