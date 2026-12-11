# Round 45b driver: WORLD local model + NW free (3,3,3,0) N4 vertices + required second hexagons E, E' (see local45.build).
import sys, local45 as L
NW=int(sys.argv[1]) if len(sys.argv)>1 else 2
res,sol,nc=L.solve(1,1,True,NW=NW,needE=True,tl=600)
print('WORLD + E/E\' required, NW',NW,'->',res,'candidate cycles',nc,flush=True)
if sol:
    for x in sorted([k for k in sol if k!='cycles'],key=str): print('   ',x,'->',sol[x])
    for c in sol['cycles']: print('    cycle',c)
