from itertools import product, combinations, permutations
from collections import Counter
nl,nr=4,4
n=nl+nr
ambient=list(product(range(nl),range(nl,n)))
counts=Counter()

def cycles(rows):
    def dfs(root, p, seen, cur):
        for w in rows[cur]:
            if w==root and len(p)>=3 and p[1]<p[-1]:
                yield p
            elif w>root and w not in seen:
                yield from dfs(root,p+[w],seen|{w},w)
    for root in range(len(rows)):
        yield from dfs(root,[root],{root},root)

def test(rows, aa, bb, counts, nl):
    n=len(rows)
    ports=set(aa+bb)
    if any(len(row&ports)>1 for row in rows): return
    if min(len(rows[v]) for v in ports)<2:return
    allowed=0
    for psi in (bb,bb[::-1]):
        pairs=list(zip(aa,psi))
        if any(b in rows[a] for a,b in pairs):continue
        allowed+=1
        f={p:n+i for i,pp in enumerate(pairs) for p in pp}
        def g(x):return f.get(x,x)
        new=[set() for _ in range(n+2)]
        choices={}
        for a in range(n):
            for b in rows[a]:
                x,y=g(a),g(b)
                assert x!=y
                new[x].add(y)
                choices.setdefault((x,y),[]).append((a,b))
        assert min(len(new[n]),len(new[n+1]))>=3
        assert all(len(new[v])==len(rows[v]) for v in range(n) if v not in ports)
        assert len(choices.get((n,n+1),()))<=2
        counts['allowed pairings']+=1
        if len(choices.get((n,n+1),()))==2:counts['parallel deletions']+=1
        for cyc in cycles(new):
            if len(cyc)%2:continue
            for edges in product(*(choices[(a,b)] for a,b in zip(cyc,cyc[1:]+cyc[:1]))):
                cuts=[i for i in range(len(cyc)) if edges[i-1][1]!=edges[i][0]]
                assert len(cuts) in (0,2)
                if not cuts:
                    assert len({a for a,b in edges})==len(cyc)
                    counts['literal even lift']+=1
                else:
                    i,j=cuts
                    segs=(edges[i:j],edges[j:]+edges[:i])
                    paths=[[seg[0][0]]+[y for x,y in seg] for seg in segs]
                    assert {p[0] for p in paths}|{p[-1] for p in paths}==ports
                    assert all(not (set(p[1:-1])&ports) for p in paths)
                    assert sum(map(len,paths))==len(set(paths[0]+paths[1]))==len(cyc)+2
                    assert all(g(p[0])!=g(p[-1]) for p in paths)
                    counts['even split linkage']+=1
    assert allowed

for mask in range(1<<len(ambient)):
    rows=[set() for _ in range(n)]
    for i,(a,b) in enumerate(ambient):
        if mask>>i&1:
            rows[a].add(b);rows[b].add(a)
    for aa,bb in product(combinations(range(nl),2),combinations(range(nl,n),2)):
        test(rows,aa,bb,counts,nl)
# The two 8-path configuration supplies two different permitted
# pairings and a length-16 quotient cycle for each.
n,nl=18,9
aa,bb=(0,1),(9,10)
paths=([0,11,2,12,3,13,4,14,1],[9,5,15,6,16,7,17,8,10])
rows=[set() for _ in range(n)]
for p in paths:
    for a,b in zip(p,p[1:]):
        assert (a<nl)!=(b<nl)
        rows[a].add(b);rows[b].add(a)
# Explicitly check witness before completion (low port degree is
# expected here; it is supplied by the girth tiles in the proof).
assert not list(cycles(rows))
assert len(set(paths[0]+paths[1]))==18 and sum(len(p)-1 for p in paths)==16
print(dict(counts))
print("Disjoint lobe core lengths",*(len(p)-1 for p in paths))
plant=Counter()
for i,v in enumerate(aa+bb):
    rows.append({v})
    rows[v].add(n+i)
test(rows,aa,bb,plant,nl)
assert plant['allowed pairings']==2 and plant['even split linkage']==2
assert plant['parallel deletions']==0
print("Separate non-parallel lobe checks:",dict(plant))
