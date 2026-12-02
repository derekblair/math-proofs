from pathlib import Path
p=Path('cover_generic.py')
s=p.read_text()
s=s.replace(' split:tuple=()',' split:tuple=()\n chain:tuple=()')
s=s.replace('def add(V,W,K,stem=0,split=()):','def add(V,W,K,stem=0,split=(),chain=()):')
s=s.replace('tuple(K),stem,split))','tuple(K),stem,split,chain))')
s=s.replace(' return items\n\ndef search', ''' if 6 in gap:
  for V in combinations(range(L+1),5):
   I=tuple((a,b,V[b]-V[a]-2*(b-a-1)) for a,b in combinations(range(5),2))
   if not all(w>=2 and V[b]-V[a]-w in gap and not D(V[b]-V[a]+w) for a,b,w in I): continue
   K=tuple((V[a],V[b]) for a,b,w in I if V[b]-V[a]>w and (w==2 or D(w)))
   if K:add(V,(1,)*5,K,chain=tuple(V[i+1]-V[i]-2 for i in range(4)))
 return items
def search''')
s=s.replace(' def profile(it):\n',' def profile(it):\n  if it.chain:\n   return tuple((it.V[a],it.V[b],2+sum(it.chain[a:b])) for a,b in combinations(range(5),2))\n')
s=s.replace('L+1+2*len(C)','L+1+5*len(C)')
s=s.replace('  def add(it):\n   U=it.V;E=[]\n   if not it.W:E=[(U[0],U[1],1)]\n   else:\n    R=L+1+2*it.i\n    E=[(v,R+(it.stem!=0 and i not in it.split),w) for i,(v,w) in enumerate(zip(U,it.W))]\n    if it.stem:E.append((R,R+1,it.stem))', '''  def item_edges(it):
   U=it.V
   if not it.W:return [(U[0],U[1],1)]
   R=L+1+5*it.i
   if it.chain:
    nodes=[R]
    E=[]
    for w in it.chain:
     if w>0:
      E.append((nodes[-1],nodes[-1]+1,w));nodes.append(nodes[-1]+1)
     else:nodes.append(nodes[-1])
    return E+[(v,w,1) for v,w in zip(U,nodes)]
   E=[(v,R+(it.stem!=0 and i not in it.split),w) for i,(v,w) in enumerate(zip(U,it.W))]
   if it.stem:E.append((R,R+1,it.stem))
   return E
  def add(it):
   U=it.V;E=item_edges(it)''')
s=s.replace('   U=it.V;R=L+1+2*it.i\n   E=[(U[0],U[1])] if not it.W else [(v,R+(it.stem!=0 and i not in it.split)) for i,v in enumerate(U)]\n   if it.stem:E.append((R,R+1))\n   for u,v in E:del G[u][v];del G[v][u]','   U=it.V\n   for u,v,w in item_edges(it):del G[u][v];del G[v][u]')
assert '2*it.i' not in s and '6 in gap' in s and 'def item_edges' in s
Path('cover_chain.py').write_text(s)
