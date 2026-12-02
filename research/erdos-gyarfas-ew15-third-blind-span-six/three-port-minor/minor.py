from itertools import combinations

def exact_minor(g,ports,T,edges):
 """Validate two disjoint connected branch sets with mapped port legs."""
 assert len(ports)==len(set(ports))==3
 assert len(T)==len(edges)==2 and T[0] and T[1]
 assert not (set(ports)&(set(T[0])|set(T[1])) or set(T[0])&set(T[1]))
 for V,E in zip(T,edges):
  assert all(x>=15 and x in g for x in V)
  assert all(u in g and v in g[u] for u,v in E)
  assert all((u in V and v in V) or (u in ports and v in V) for u,v in E)
  assert all(any(u==p and v in V for u,v in E) for p in ports)
  S={min(V)}
  while True:
   A=S|{v for u,v in E if u in S and v in V}|{u for u,v in E if v in S and u in V}
   if A==S:break
   S=A
  assert S==set(V)
 # Contract the two real branch sets, and the auxiliary connected ring
 # attached by private legs to the three immutable terminal copies. The
 # explicitly validated six real edges plus three ring legs form K_3,3.
 return tuple(sorted(set(ports)|set(T[0])|set(T[1])))

def three_port_minor(g,ports):
 P=tuple(sorted(x for x in ports if x in g))
 if len(P)<3:return
 H={u:tuple(sorted(v for v in g[u] if v>=15)) for u in g if u>=15}
 # A candidate port must touch each of the two branch sets separately.
 P=tuple(x for x in P if len(H[x])>=2)
 for A in combinations(P,3):
  # BFS forest of H minus A. Components not touching all three can be ignored.
  seen=set(A); good=[]
  for s in H[A[0]]:
   if s in seen:continue
   L=[s];seen.add(s);par={s:None}; at={}
   for u in L:
    for v in H[u]:
     if v in A:at.setdefault(v,u)
     elif v not in seen:
      seen.add(v);par[v]=u;L.append(v)
   if len(at)!=3:continue
   edges={(v,u) for v,u in at.items()};V={s}
   for u in at.values():
    while u not in V:
     V.add(u);z=par[u];edges.add((z,u));u=z
   good.append((frozenset(V),tuple(sorted(edges))))
   if len(good)==2:
    yield_w=exact_minor(g,A,tuple(z[0] for z in good),tuple(z[1] for z in good))
    return yield_w
