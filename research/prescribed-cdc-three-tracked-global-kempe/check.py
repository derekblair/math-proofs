from random import Random
from itertools import combinations
r=Random(76087)
def case():
 G=[{} for _ in range(70)]
 G[0][1]=G[1][0]=r.randint(1,3)
 leaves=[0,1];n=2
 for _ in range(30):
  i=r.randrange(len(leaves));x=leaves.pop(i)
  c=next(iter(G[x].values()))
  colors=[d for d in (1,2,3) if d!=c]
  r.shuffle(colors)
  for d in colors:
   G[x][n]=G[n][x]=d;leaves.append(n);n+=1
 G=G[:n];ls=[[],[],[],[]]
 for x in leaves:ls[next(iter(G[x].values()))].append(x)
 labels={};pair=[]
 for c in range(1,4):
  r.shuffle(ls[c])
  if len(ls[c])%2:labels[ls[c].pop()]=0
  for i in range(0,len(ls[c]),2):
   m=0 if c==1 and i<4 else r.randrange(5)
   for x in ls[c][i:i+2]:labels[x]=m
   if c==1 and i<4:pair.extend(ls[c][i:i+2])
 if len(pair)<4 or set(labels.values())!=set(range(5)):return False
 def cut(x,p,M):
  if x in labels:return (99,0) if (1<<labels[x])&M else (0,99)
  out=[0,0]
  for y in G[x]:
   if y==p:continue
   a,b=cut(y,x,M);out[0]+=min(a,b+1);out[1]+=min(a+1,b)
  return out
 root=next(x for x in range(n) if x not in labels)
 if any(min(cut(root,-1,M))<4 for M in range(1,16)):return False
 track=set(pair[:3]);paths=[];c,d=1,r.randrange(2,4)
 seen=set()
 for x in leaves:
  if x in seen or next(iter(G[x].values())) not in (c,d):continue
  p=-1;z=x;E=[]
  while True:
   ys=[y for y,f in G[z].items() if y!=p and f in (c,d)]
   if not ys:break
   [y]=ys;E.append((z,y));p,z=z,y
  seen.update((x,z));paths.append((x,z,E))
 mdeg=[0]*5
 for x,y,_ in paths:mdeg[labels[x]]+=1;mdeg[labels[y]]+=1
 assert all(v%2==0 for v in mdeg)
 e=next(j for j,(x,y,_) in enumerate(paths) if x in track or y in track)
 x,y,_=paths[e];a,b=labels[x],labels[y]
 def find(a,b,seen):
  if a==b:return []
  seen.add(a)
  for j,(x,y,_) in enumerate(paths):
   if j==e:continue
   X,Y=labels[x],labels[y]
   z=Y if X==a else X if Y==a else -1
   if z<0 or z in seen:continue
   q=find(z,b,seen)
   if q is not None:return [j]+q
  return None
 cycle=[e]+find(a,b,set()) if a!=b else [e]
 for j in cycle:
  for u,v in paths[j][2]:
   G[u][v]^=c^d;G[v][u]^=c^d
 sums=[0]*5
 for x,m in labels.items():sums[m]^=next(iter(G[x].values()))
 assert sums==[0]*5 and all(set(G[x].values())=={1,2,3} for x in range(n) if x not in labels)
 assert {next(iter(G[x].values())) for x in track}=={c,d}
 return True
tot=sum(case() for _ in range(500))
assert tot>=100
print('exact proper colouring, robust five-mark cut, Kempe-path cycle and preserved load checks:',tot,'literal fixtures')
