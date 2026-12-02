"""Finite exact test for a literal small blue shore and arbitrary opposite side."""
from itertools import combinations, product
from collections import defaultdict


def match(S):
 if not S:yield ();return
 x,*T=S
 for y in T:
  for rec in match(tuple(v for v in T if v!=y)):yield ((x,y),)+rec


def conn(P,Q):
 V={x for e in P for x in e}
 A={min(V)}
 for _ in range(len(V)):
  B=A|{y for x,y in P+Q if x in A}|{x for x,y in P+Q if y in A}
  if B==A:return V==A
  A=B
 return False


def edge(x,y):return tuple(sorted((x,y)))


def support(n,edges,ports):
 """Exact support of each subset up to eight labels, ignoring colors."""
 occ={x:tuple(i for i,u in enumerate(ports) if u==x) for x in range(n)}
 out=defaultdict(set)
 for j in (1,2):
  for M in combinations(edges,n-j):
   deg=[0]*n;adj=[[] for x in range(n)];valid=True
   for x,y in M:
    deg[x]+=1;deg[y]+=1
    if deg[x]>2 or deg[y]>2:valid=False;break
    adj[x].append(y);adj[y].append(x)
   if not valid:continue
   visited=set();groups=[]
   for start in range(n):
    if start in visited or deg[start]==2:continue
    s,v=None,start
    while True:
     visited.add(v)
     paths=[y for y in adj[v] if y!=s]
     if not paths:break
     s,v=v,paths[0]
    if v==start:
     if len(occ[v])!=2:break
     pairs=[occ[v]]
    else:pairs=[edge(x,y) for x,y in product(occ[start],occ[v])]
    groups.append(pairs)
   if len(visited)!=n:continue
   for L in product(*groups):
    if not L:continue
    G=tuple(sorted(L)); V=tuple(sorted(x for e in G for x in e))
    if len(V)==2*j:out[V].add(G)
 return out

M=list(match(tuple(range(8))))
D={(s,m):tuple(t for t in match(s) if conn(m,t)) for j in (2,4)
   for s in combinations(range(8),2*j) for m in match(s)}
ix={P:i for i,P in enumerate(M)}
H=[sum(1<<j for j,Q in enumerate(M) if conn(P,Q)) for P in M]


def mask_forbidden(S):
 """Find completions where A=1 is impossible under no smaller splice."""
 def blocked(C):
  labels=tuple(sorted(u for e in C for u in e))
  X=S[labels]
  return not any(all(not conn(P,Q) for P in X) for Q in D[labels,C])
 bad=0
 for j,Z in enumerate(M):
  one=[]
  for e in Z:
   one.append((e,) not in S[e])
  pairs=[not (blocked((Z[0],Z[i])) or blocked(tuple(e for j,e in enumerate(Z) if j not in (0,i)))) for i in (1,2,3)]
  ok=False
  for x in product((0,1),repeat=4):
   if sum(x)%2 or any(z and not ok for z,ok in zip(x,one)):continue
   if all((1^x[0]^x[i])==0 or pairs[i-1] for i in (1,2,3)):
    ok=True;break
  if not ok:bad|=1<<j
 return bad


def expand_span(rows):
 S={0}
 for x in rows:
  if x not in S:S.update(x^s for s in tuple(S))
 return S



def graph_cases(n):
    blue=tuple(edge(x,(x+1)%n) for x in range(n))
    E=tuple(x for x in combinations(range(n),2) if x not in set(blue))
    co={x:i for i,x in enumerate(E)}
    # Dihedral relabelings of the fixed blue cycle; retain only canonical red forests.
    perm=[]
    for flip in (-1,1):
        for shift in range(n):
            perm.append({x:(shift+flip*x)%n for x in range(n)})
    for R in combinations(E,n-4):
        par=list(range(n));deg=[0]*n
        def root(i):
            while par[i]!=i:i=par[i]
            return i
        for x,y in R:
            u,v=root(x),root(y)
            deg[x]+=1;deg[y]+=1
            if u==v or deg[x]>2 or deg[y]>2:break
            par[u]=v
        else:
            if any(tuple(sorted(edge(p[x],p[y]) for x,y in R))<R for p in perm):continue
            ports=tuple(v for v in range(n) for _ in range(2-deg[v]))
            refs=defaultdict(list)
            for j,v in enumerate(ports):refs[root(v)].append(j)
            P=tuple(sorted(tuple(xs) for xs in refs.values()))
            assert len(ports)==8 and len(P)==4 and all(len(e)==2 for e in P)
            yield blue,R,ports,P



def row_witness(rows,target,bad):
    basis={}
    for i,row in enumerate(rows):
        if not (bad>>i&1):continue
        combo=1<<i
        while row:
            j=row.bit_length()-1
            if j not in basis:basis[j]=(row,combo);break
            x,y=basis[j];row^=x;combo^=y
    combo=0
    while target:
        j=target.bit_length()-1
        if j not in basis:return None
        x,y=basis[j];target^=x;combo^=y
    assert combo & ~bad==0
    return combo


def main():
    from collections import Counter
    from sys import argv
    lo=int(argv[1]) if len(argv)>1 else 4
    hi=int(argv[2]) if len(argv)>2 else 9
    assert Counter(v.bit_count() for v in expand_span(H)) == {0:1,48:105,56:150}
    expected=[1,1,6,29,242,2273]
    for n in range(lo,hi+1):
        total=0;max_witness=0;minbad=106
        for blue,R,ports,P in graph_cases(n):
            X=support(n,blue+R,ports)
            a=ix[P];bad=mask_forbidden(X)
            total+=1;minbad=min(minbad,bad.bit_count())
            witness=row_witness(H,H[a],bad)
            if witness is None:
                print('unresolved',n,R,ports,P,flush=True)
                raise AssertionError('short-shore cutoff not certified')
            row=0
            for i in range(105):
                if witness>>i&1:row^=H[i]
            assert row==H[a]
            max_witness=max(max_witness,witness.bit_count())
        if n<=9:assert total==expected[n-4]
        print(n,total,'literal shore orbits; minimum forbidden',minbad,
              'max length row certificate',max_witness,flush=True)

if __name__=='__main__':main()
