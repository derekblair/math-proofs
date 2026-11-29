from census import *
def verify(n,es,f):
 m=len(es)
 assert len(f)==n and len(set(f))==n and min(f)>=0 and max(f)<=m
 assert sorted(abs(f[u]-f[v]) for u,v in es)==list(range(1,m+1))
def extend(es,f,u,v):
 assert f[u]==0 and f[v]==2
 n,m=len(f),len(es)
 a,b,x,y=range(n,n+4)
 assert tuple(sorted((u,v))) in es
 out=[e for e in es if e!=tuple(sorted((u,v)))]
 out.extend(tuple(sorted(e)) for e in [(a,b),(a,x),(a,y),(b,x),(b,y),(u,x),(v,y)])
 new=[v+3 for v in f]+[0,2,m+5,m+6]
 verify(n+4,out,new)
 olddeg=Counter(v for e in es for v in e)
 newdeg=Counter(v for e in out for v in e)
 assert all(newdeg[v]==olddeg[v] for v in range(n))
 assert all(newdeg[v]==3 for v in range(n,n+4))
 return out,new,a,b
def records(p):
 for row in open(p):
  g,*f=row.split()
  if f[0]!='?':yield g,list(map(int,f))
for n in (18,20):
 checked={}
 for p in [Path(f'maxbridge{n}.labels'),Path(f'maxbridge{n}-hard.labels')]:
  if p.exists():
   for g,f in records(p):
    nn,es=edges(g); assert nn==n
    verify(n,es,f)
    assert any(abs(f[u]-f[v])==len(es) for u,v,_ in sides(n,es))
    assert g not in checked
    checked[g]=f
 assert set(checked)==set(Path(f'bridged{n}.g6').read_text().split())
 print(n,'max-bridge independently verified',len(checked))
 count=bridge=0
 for g,f in records(src/f'labels{n}.txt'):
  nn,es=edges(g); assert nn==n
  m=len(es)
  for a,b in [(0,2),(m,m-2)]:
   if a in f and b in f and tuple(sorted((f.index(a),f.index(b)))) in es:
    count+=1
    bridge+=tuple(sorted((f.index(a),f.index(b)))) in [(u,v) for u,v,_ in sides(n,es)]
    if count<=100:
     u,v=f.index(a),f.index(b)
     ff=f if a==0 else [m-z for z in f]
     ee=es
     for i in range(20):
      ee,ff,u,v=extend(ee,ff,u,v)
    break
 print(n,'existing certificate diamond seed', count,'of which used a bridge',bridge)
for n in (18,20):
 pairs=set()
 for row,(g,f) in zip(open(f'bridge-each{n}.in'),records(f'bridge-each{n}.labels'),strict=True):
  h,a,b=row.split(); a,b=int(a),int(b); assert h==g
  assert f[:2]==[a,b]; f=f[2:]
  nn,es=edges(g);assert nn==n
  verify(n,es,f)
  assert (a,b) in [(u,v) for u,v,_ in sides(n,es)]
  assert abs(f[a]-f[b])==len(es)
  assert (g,a,b) not in pairs
  pairs.add((g,a,b))
 allpairs={(g,u,v) for g in Path(f'bridged{n}.g6').read_text().split() for u,v,_ in sides(*edges(g))}
 for p in [Path(f'maxbridge{n}.labels'),Path(f'maxbridge{n}-hard.labels')]:
  if p.exists():
   for g,f in records(p):
    nn,es=edges(g)
    pair=[(g,u,v) for u,v,_ in sides(nn,es) if abs(f[u]-f[v])==len(es)]
    assert len(pair)==1 and pair[0] not in pairs
    pairs.add(pair[0])
 assert pairs==allpairs
 print(n,'each prescribed bridge independently verified',len(pairs))
found=set()
for g,f in records('diamond-hard20.labels'):
 n,es=edges(g)
 verify(n,es,f)
 u,v=f.index(0),f.index(2)
 for _ in range(20): es,f,u,v=extend(es,f,u,v)
 found.add(g)
assert found==set((src/'remaining20.g6').read_text().split())
print('all 26 hard order20 graphs have independently checked iterative diamond seeds')
