from itertools import combinations
def graph(edges,kill=None):
 g={}
 for u,v in edges:
  if kill and kill in (u,v):continue
  g.setdefault(u,set()).add(v);g.setdefault(v,set()).add(u)
 return g
def paths(g,u,v,vis=()):
 if u==v:yield vis+(v,);return
 cur=vis+(u,)
 for w in sorted(g.get(u,set())-set(cur)):
  yield from paths(g,w,v,cur)
def spectrum(g,u,v):
    return {len(w)-1 for w in paths(g,u,v)}
old=['au','av','bw','bz','uw','vz','ac','bc','uq','wq','vp','zr']
new=['av','bw','bz','vz','ac','bc','wq','vp','zr','wz','aq']
H,K=graph(old),graph(new)
assert 'v' not in H['w']
assert {'p','q','r'} == {u for u in K if u in 'pqr'}
assert set(H)-set(K)=={'u'}
assert {x:len(v) for x,v in K.items()}==dict(a=3,b=3,c=2,v=3,w=3,z=4,p=1,q=2,r=1)
assert all(len(K[x]&K[y])<=1 for x,y in combinations(K,2))
assert len(K)-2==7
for i,(u,v) in enumerate(('qp','qr','pr')):
    s=spectrum(K,u,v)
    if i<2:
        assert K['r' if i==0 else 'p'].__len__()==1
        assert s=={3,4,5,6,7}
        assert s-{3}<=spectrum(H,u,v)
    else:
        assert s=={3,6,7}
        assert s<=spectrum(graph(old,'q'),u,v)
assert set('avp').isdisjoint('qwb') and set('auq').isdisjoint('rzb')
assert all(dst in H[src] for L in ('avp','qwb','auq','rzb') for src,dst in zip(L,L[1:]))
print('PASS: matched shared-arm strict replacement, old/new spectra, q-avoiding p–r mask, degree and C4 checks')
