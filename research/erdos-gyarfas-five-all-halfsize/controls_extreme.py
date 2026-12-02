from itertools import combinations
from scout3 import D
from extreme_cap import cap,maxextreme

def paths(G,s,t,visited):
    if s==t:
        yield 0;return
    for w,k in G[s].items():
        if w not in visited:
            for u in paths(G,w,t,visited|{w}):yield u+k

def from_graph(L,delta,items):
    G=[{} for _ in range(L+1)]
    seen=[]
    def add(a,b,w):
        for h in paths(G,a,b,{a}):
            if D(h+w):seen.append(h+w)
        G[a][b]=G[b][a]=w
    for a in range(L): add(a,a+1,1)
    for a,b,k in items:
        if k==1:add(a,b,1)
        else:
            m=len(G);G.append({})
            add(a,m,1);add(m,b,k-1)
    return not seen and all(L-v in delta for v in paths(G,0,L,{0}))
count=0
for L in range(6,13):
 for positive in combinations(range(1,min(8,L-2)),3):
    delta={0,*positive};d=positive[-1]
    kinds=[(a,b,b-a-d) for a,b in combinations(range(L+1),2) if b-a-d in (1,2,4,8) and not D(2*(b-a)-d)]
    for (a,b,k),(c,e,h) in combinations(kinds,2):
        if b<=c or e<=a: calc=False
        elif (a<=c and e<=b) or (c<=a and b<=e):calc=False
        else:
          ov=min(b,e)-max(a,c)
          calc=2*d-2*ov in delta and not D(2*(max(b,e)-min(a,c))-2*d)
        actual=from_graph(L,delta,[(a,b,k),(c,e,h)])
        assert actual==calc,(L,delta,(a,b,k),(c,e,h),calc,actual)
        count+=1
assert [cap(S,2) for S in [(4,55,59,63),(8,47,55,63),(8,55,59,63)]]==[53,62,56]
print('Literal two-item path/cycle replay:',count,'largest-deficit interval pairs.')
