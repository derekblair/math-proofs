# Round 46 (b): is the l=2 world (LP escape: 275989 h1 0.232 + h2 0.116, all shared paths of length 2) locally realizable?
# Vertex-level model with z-identity (local46 = local45 generalised). Each realization is re-checked without a solver
# (brute-force cycles <= 6, c6, and the shared-path length of every meeting pair).
import sys, itertools
sys.path.insert(0,'.'); import local46 as L
def brute(sol, anc_mode, s):
    G={}
    def add(p,q): G.setdefault(p,set()).add(q); G.setdefault(q,set()).add(p)
    for i in range(6):
        add('v',('u',i))
        for j in range(5): add(('u',i),('z',i,j))
    y1=('c',0,0,0); y2=('c',0,1,0) if anc_mode=='h2' else (('c',0,s,0) if s==1 else ('c',0,0,1))
    alias={('c',1,0,0):y1}
    if anc_mode=='h2': alias[('c',1,1,0)]=y2
    else: alias[('c',2,0,0)]=y2
    for i in range(6):
        for j in range(5):
            for k in range(5):
                y=('c',i,j,k); add(('z',i,j),alias.get(y,y))
    for x,ys in sol.items():
        if x=='cycles': continue
        if x[0]!='w': add(x,x[0])
        for y in ys: add(x,y)
    V=sorted(G,key=str); rank={v:k for k,v in enumerate(V)}; cyc={}
    for s0 in V:
        st=[(s0,[s0])]
        while st:
            v,path=st.pop()
            for w in G[v]:
                if w==s0 and len(path)>=3:
                    cyc[frozenset(frozenset((path[k],path[(k+1)%len(path)])) for k in range(len(path)))]=path
                elif w not in path and rank[w]>rank[s0] and len(path)<6: st.append((w,path+[w]))
    lens=sorted(set(len(p) for p in cyc.values()))
    c6={}
    for es,p in cyc.items():
        for v in p: c6.setdefault(v,[]).append(es)
    bad=0; shl=set()
    for v,l in c6.items():
        if len(l)>2: bad+=1
        if len(l)==2: shl.add(len(l[0]&l[1]))
    return dict(maxdeg=max(len(G[v]) for v in G),lengths=lens,ncyc=len(cyc),maxc6=max(len(l) for l in c6.values()),shared_lengths=sorted(shl),violations=bad)
cases=[('h2 root (interior), split 1+1, u2 = off-cycle h2', dict(anc_mode='h2',wmode='l2',c6u=(2,2,2,0,0,0),kfix={('u',2):2}),1,1),
       ('h2 root (interior), split 2+0, u2 = off-cycle h2', dict(anc_mode='h2',wmode='l2',c6u=(2,2,2,0,0,0),kfix={('u',2):2}),2,1),
       ('h1 root (endpoint, l(v)=2), split 1+1', dict(anc_mode='h1',wmode='l2',c6u=(2,2,2,0,0,0)),1,0),
       ('h1 root (endpoint, l(v)=2), split 2+0', dict(anc_mode='h1',wmode='l2',c6u=(2,2,2,0,0,0)),2,0)]
for name,kw,split,s in cases:
    res,sol,nc=L.solve(split,s,True,tl=300,**kw)
    print(name,'->',res,'candidate cycles',nc,flush=True)
    if sol:
        print('   brute force:',brute(sol,kw['anc_mode'],s))
        for x in sorted([k for k in sol if k!='cycles'],key=str): print('    ',x,'->',sol[x])
        for c in sol['cycles']: print('     cycle',c)
