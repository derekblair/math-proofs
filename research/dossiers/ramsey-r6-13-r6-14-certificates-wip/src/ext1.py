# [HP] exact one-vertex extension of an (s,t)-colouring via CEGAR SAT.
# x_u = 1 iff new vertex joined in RED to u. Need: no red K_{s-1} inside N, no blue K_{t-1} inside V\N.
import sys, subprocess, time
from pysat.solvers import Solver
red=sys.argv[1]; s=int(sys.argv[2]); t=int(sys.argv[3]); lim=float(sys.argv[4]) if len(sys.argv)>4 else 3600
blue=red.replace('_red','_blue')
n=int(open(red).readline())
def clq(path,k,sub):
    open('/tmp/hp_sub.txt','w').write(' '.join(map(str,sub)))
    o=subprocess.run(['./maxclq',path,str(k),'/tmp/hp_sub.txt'],capture_output=True,text=True).stdout.split()
    return None if o[0]=='NONE' else list(map(int,o[1:]))
S=Solver(name='cd19'); t0=time.time(); nr=nb=0
it=0
while time.time()-t0<lim:
    it+=1
    if not S.solve(): print(f'UNSAT: no one-vertex extension (red cl {nr}, blue cl {nb}) {time.time()-t0:.1f}s'); break
    m=set(l for l in S.get_model() if l>0); N=[u for u in range(n) if u+1 in m]; B=[u for u in range(n) if u+1 not in m]
    added=0
    for _ in range(50):
        c=clq(red,s-1,N)
        if not c: break
        S.add_clause([-(u+1) for u in c]); nr+=1; added+=1; N=[u for u in N if u!=c[0]]
    for _ in range(50):
        c=clq(blue,t-1,B)
        if not c: break
        S.add_clause([(u+1) for u in c]); nb+=1; added+=1; B=[u for u in B if u!=c[0]]
    if added==0:
        print("EXTENSION FOUND, red nbhd:",N); break
    if it%20==0: print(f'  it {it} clauses red {nr} blue {nb} t={time.time()-t0:.0f}s',flush=True)
print("END", time.time()-t0)
