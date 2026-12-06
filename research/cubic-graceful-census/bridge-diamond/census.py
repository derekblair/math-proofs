from collections import Counter
from pathlib import Path
import sys
src=Path(sys.argv[1] if len(sys.argv)>1 else '../cubic-graceful18')
def edges(g):
 n=ord(g[0])-63
 return n,[(u,v) for i,(u,v) in enumerate((u,v) for v in range(n) for u in range(v))
           if (ord(g[1+i//6])-63)>>(5-i%6)&1]
def sides(n,es):
 adj=[[] for _ in range(n)]
 for u,v in es:adj[u].append(v);adj[v].append(u)
 tin=[-1]*n;low=[0]*n;time=0; bb=[]
 def dfs(v,p):
  nonlocal time
  tin[v]=low[v]=time;time+=1;s=1
  for u in adj[v]:
   if u==p:continue
   if tin[u]>=0:low[v]=min(low[v],tin[u]);continue
   t=dfs(u,v);s+=t;low[v]=min(low[v],low[u])
   if low[u]>tin[v]:bb.append((min(u,v),max(u,v),min(t,n-t)))
  return s
 assert dfs(0,-1)==n
 return bb
for n in (18,20) if __name__ == "__main__" else ():
 hard=set((src/('remaining20.g6' if n==20 else 'remaining.g6')).read_text().split())
 hist=Counter(); hh=Counter(); diffs=Counter();patterns=Counter()
 with open(src/f'labels{n}.txt') as f:
  for row in f:
   g,*labels=row.split(); nn,es=edges(g);assert nn==n
   bb=sides(n,es);hist[len(bb)]+=1
   if g in hard:hh[len(bb)]+=1
   xs=list(map(int,labels[:n]))
   for u,v,s in bb:
    diffs[abs(xs[u]-xs[v])]+=1;patterns[s]+=1
 print(n, sorted(hist.items()),'hard',sorted(hh.items()),'sides',sorted(patterns.items()),'bridge labels', sorted(diffs.items()))
