# [HP] map a coarse-orbit solution to finer-orbit seed (same code => same d_orbits)
import pickle,sys
A=pickle.load(open(sys.argv[1]+'.pkl','rb')); B=pickle.load(open(sys.argv[2]+'.pkl','rb'))
sol=[int(x) for x in open(sys.argv[3]).read().split()[1:]]
d=set()
for i in sol: d.update(A['g_orbits'][A['cap_ids'][i]])
d2g={}
for g,go in enumerate(B['g_orbits']):
    for o in go: d2g[o]=g
inv={g:i for i,g in enumerate(B['cap_ids'])}
gs={d2g[o] for o in d}; assert all(g in inv for g in gs)
open(sys.argv[4],'w').write(' '.join(str(inv[g]) for g in gs)); print(len(gs),'fine orbits')
