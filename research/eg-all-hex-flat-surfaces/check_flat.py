from collections import Counter, defaultdict
from itertools import product
import json
# basis axes are at 60 degrees; cell splits by edge (1,0)--(0,1)
sides={(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)}
refs=[]
for u,v in product(sides,repeat=2):
    if (u[0]-v[0],u[1]-v[1]) in sides and u[0]*v[1]-u[1]*v[0]==-1:
        refs.append((u,v))
assert len(refs)==6
def tiling(a,b,c):
    def red(x,y):
        q,y=divmod(y,c)
        return (x-q*b)%a+a*y
    ts=[]
    for x,y in product(range(a),range(c)):
        ts.append(tuple(sorted((red(x,y),red(x+1,y),red(x,y+1)))))
        ts.append(tuple(sorted((red(x+1,y+1),red(x+1,y),red(x,y+1)))))
    def coord(i):return i%a,i//a
    return red, coord, ts

def graph(n,ts):
    if any(len(set(t))!=3 for t in ts) or len(set(ts))!=len(ts):return
    E=defaultdict(list)
    lids=[defaultdict(list) for _ in range(n)]
    for i,(x,y,z) in enumerate(ts):
        for u,v in ((x,y),(x,z),(y,z)): E[u,v].append(i)
        for u,v,w in ((x,y,z),(y,x,z),(z,x,y)):
            lids[u][v].append(w);lids[u][w].append(v)
    if any(len(t)!=2 for t in E.values()):return
    for link in lids:
        if len(link)!=6 or any(len(a)!=2 for a in link.values()):return
        todo=list(link)[:1]; done=set(todo)
        while todo:
            for i in link[todo.pop()]:
                if i not in done: done.add(i);todo.append(i)
        if len(done)!=len(link):return
    G=[set() for _ in ts]
    for i,j in E.values():G[i].add(j);G[j].add(i)
    if not all(len(S)==3 for S in G):return
    return G,E
def certify(G):
    for L in (8,16):
        for v in range(len(G)):
            path=[v]
            def rec(u,mark,left):
                if not left: return v in G[u]
                for w in sorted(G[u]):
                    if w>v and not (mark>>w)&1:
                        path.append(w)
                        if rec(w,mark|1<<w,left-1):return True
                        path.pop()
                return False
            if rec(v,1<<v,L-1):
                assert len(path)==len(set(path))==L
                assert all(w in G[u] for u,w in zip(path,path[1:]+path[:1]))
                return path
    raise AssertionError(G)

def main(limit=44):
    ledger=Counter(); certificates=[]
    for a in range(1,limit+1):
      for c in range(1,limit//a+1):
        n=a*c
        for b in range(a):
          red,coord,ts=tiling(a,b,c)
          F=graph(n,ts)
          if F is None:continue
          G,E=F
          ledger['cover']+=1
          if n<=11:
              C=certify(G)
              ledger['torus'+str(len(C))]+=1
              certificates.append(['torus',[a,b,c],C])
          if n%2:continue
          idx={t:i for i,t in enumerate(ts)}
          for (ux,uy),(vx,vy) in refs:
            def Ap(x,y):return ux*x+vx*y,uy*x+vy*y
            if red(*Ap(a,0)) or red(*Ap(b,c)):continue
            for tx,ty in map(coord,range(n)):
                A1,A2=Ap(tx,ty)
                if red(A1+tx,A2+ty):continue
                perm=[]
                for i in range(n):
                    X,Y=Ap(*coord(i));perm.append(red(X+tx,Y+ty))
                assert all(perm[perm[i]]==i for i in range(n))
                if any(perm[i]==i for i in range(n)):continue
                if any(perm[u]==v and perm[v]==u for u,v in E):continue
                tsperm=[idx[tuple(sorted(perm[i] for i in t))] for t in ts]
                if any(j==i for i,j in enumerate(tsperm)):continue
                ledger['free_affine']+=1
                orb={}
                for i in range(n):
                    if i<perm[i]: orb[i]=orb[perm[i]]=len(orb)//2
                qs=[tuple(sorted(orb[k] for k in t)) for i,(j,t) in enumerate(zip(tsperm,ts)) if i<j]
                F2=graph(n//2,qs)
                if F2:
                    C=certify(F2[0])
                    ledger['klein'+str(len(C))]+=1
                    certificates.append(['klein',[a,b,c],[[ux,uy],[vx,vy]],[tx,ty],C])
    print(sorted(ledger.items()))
    with open('WITNESSES.json','w') as f: json.dump(certificates,f,indent=1);f.write('\n')
if __name__=='__main__':main()
