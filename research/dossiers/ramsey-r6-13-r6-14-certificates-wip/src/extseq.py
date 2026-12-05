# [HP] sequential one-vertex extensions of an (s,t)-colouring by exact CEGAR SAT (red nbhd N of new vertex:
# no red K_{s-1} in N, no blue K_{t-1} in V\N). Writes runs/<tag>_<n>_red.txt for every success. Resumable: starts from the largest existing file.
import sys, subprocess, time, glob, os
from pysat.solvers import Solver
tag=sys.argv[1]; s=int(sys.argv[2]); t=int(sys.argv[3]); target=int(sys.argv[4]); BL=int(sys.argv[5]) if len(sys.argv)>5 else 30
def files(): 
    fs=sorted(glob.glob(f'../runs/{tag}_*_red.txt'),key=lambda f:int(f.split('_')[-2])); return fs[-1]
def load(p):
    L=open(p).read().split(); n=int(L[0]); return n,[[int(c) for c in r] for r in L[1:1+n]]
def write(M,p):
    open(p,'w').write(f"{len(M)}\n"+'\n'.join(''.join(map(str,r)) for r in M)+'\n')
def clq(path,k,sub):
    open(f'/tmp/hp_{tag}_sub.txt','w').write(' '.join(map(str,sub)))
    o=subprocess.run(['./maxclq',path,str(k),f'/tmp/hp_{tag}_sub.txt'],capture_output=True,text=True).stdout.split()
    return None if o[0]=='NONE' else list(map(int,o[1:]))
while True:
    red=files(); n,M=load(red); blue=red.replace('_red','_blue')
    if not os.path.exists(blue): write([[0 if i==j else 1-M[i][j] for j in range(n)] for i in range(n)],blue)
    if n>=target: print('target reached',n,flush=True); break
    print(f'[{time.strftime("%H:%M:%S")}] extending n={n}',flush=True)
    S=Solver(name='cd19'); t0=time.time(); nr=nb=0; it=0; ok=None
    while True:
        it+=1
        if not S.solve(): ok=False; break
        m=set(l for l in S.get_model() if l>0); N=[u for u in range(n) if u+1 in m]; B=[u for u in range(n) if u+1 not in m]
        added=0
        for _ in range(30):
            c=clq(red,s-1,N)
            if not c: break
            S.add_clause([-(u+1) for u in c]); nr+=1; added+=1; N=[u for u in N if u!=c[0]]
        if added==0:
            for _ in range(BL):
                c=clq(blue,t-1,B)
                if not c: break
                S.add_clause([(u+1) for u in c]); nb+=1; added+=1; B=[u for u in B if u!=c[0]]
        if added==0: ok=True; break
        if it%10==0: print(f'   it {it} red {nr} blue {nb} {time.time()-t0:.0f}s',flush=True)
    if not ok: print(f'UNSAT at n={n}: no one-vertex extension ({nr} red, {nb} blue clauses, {time.time()-t0:.0f}s)',flush=True); break
    N=[u for u in range(n) if u+1 in m]
    M2=[r+[1 if i in set(N) else 0] for i,r in enumerate(M)]; M2.append([1 if j in set(N) else 0 for j in range(n)]+[0])
    write(M2,f'../runs/{tag}_{n+1}_red.txt'); print(f'EXTENDED to n={n+1} (|N|={len(N)}, {nr} red/{nb} blue clauses, {time.time()-t0:.0f}s)',flush=True)
