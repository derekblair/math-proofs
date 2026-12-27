import pathlib,sys,json
root=pathlib.Path(__file__).parent
q,D,target=8,78,24
n=D+1;k=D//q
def low(x):return (x & -x).bit_length()-1
def bits(x):
 while x:
  i=low(x);yield i;x&=x-1
def mk(sel):
 F={q*d if sel>>(d-1)&1 else d for d in range(1,k+1)}
 def deg(v):return D-sum((v>=f)+(v+f<=D) for f in F)
 order=[0]+sorted(range(1,n),key=lambda a:(-deg(a),a))
 adj=[sum(1<<j for j,w in enumerate(order) if v!=w and abs(v-w) not in F) for v in order]
 nodes=0;leaves=0
 def solve(P,r):
  nonlocal nodes,leaves
  nodes+=1
  assert r>0
  groups=[];vs=[];colors=[];remaining=P
  while remaining:
   g=[];Q=remaining
   while Q:
    v=low(Q);b=1<<v;g.append(v);vs.append(v);colors.append(len(groups)+1);remaining&=~b;Q&=~(b|adj[v])
   groups.append(g)
  def rest(j,P):
   nonlocal leaves
   if j<0 or colors[j]<r:
    gg=[[order[v] for v in group if P>>v&1] for group in groups[:0 if j<0 else colors[j]]]
    # Independent checker on actual selected labels for every generated leaf.
    assert len(gg)<r
    assert set(order[v] for v in bits(P)) <= set(x for g in gg for x in g)
    assert all(x==y or abs(x-y) in F for g in gg for x in g for y in g)
    leaves+=1
    return '.color '+str(gg)
   v=vs[j];b=1<<v
   assert P&b
   yes=solve(P&adj[v],r-1)
   no=rest(j-1,P&~b)
   return f'.split {order[v]} ({yes}) ({no})'
  return rest(len(vs)-1,P)
 cert=solve(adj[0],target-1)
 return cert,nodes,leaves
total=leaves=0
for batch in range(32):
 lines=['import CliqueQ8','namespace SidonClique']
 for sel in range(batch*16,(batch+1)*16):
  cert,a,b=mk(sel);total+=a;leaves+=b
  lines+=[f'def q8Cert{sel:03d} : Cert := {cert}',
    f'theorem q8Check{sel:03d} : check (q8Adj {sel}) (q8Candidates {sel}) 23 q8Cert{sel:03d} = true := by decide',
    f'#print axioms q8Check{sel:03d}']
 lines+=['end SidonClique']
 (root/f'Q8Part{batch:02d}.lean').write_text('\n'.join(lines)+'\n')
 print(batch,total,leaves,flush=True)
print("TOTAL",total,leaves)

