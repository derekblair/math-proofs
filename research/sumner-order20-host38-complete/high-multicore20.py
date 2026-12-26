#!/usr/bin/env python3
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations
from collections import Counter
import inspect,json,sys
K=SourceFileLoader('q','hall-heart20-control.py').load_module()
base=inspect.getsource(K.mayfail)
base=base.replace('def mayfail(A,H,bs,lo,hi,root=None,sign=0,dRole=19):','def testHall(A,H,bs,bounds):')
r=base.index('    need=');e=base.index('\n',r)
base=base[:r]+'''    need={u:max(0,bounds[u,s]-d+1) for u,s in U.items()}'''+base[e:]
env={'subsets':K.subsets}; exec(base,env)
testHall=env['testHall']
def bounds(H,chosen,s,minhigh,lo,hi):
    return {(u,z):max((lo if z==-1 else hi),minhigh if z==s and u in chosen else 0)
            for u in H for z in (-1,1)}
def schedule(A,H,chosen,B):
    if min(B.values())>=len(H)-1:return True
    left=set(H)-set(chosen);P={}
    queue=list(chosen)
    while queue:
        u=queue.pop()
        for v in A[u]:
            if v in left:
                left.remove(v);P[v]=u;queue.append(v)
    assert not left
    d={v:B[p,A[p][v]] for v,p in P.items()}
    for z in set(d.values()):
        C=set()
        for v in d:
            if d[v]>z:continue
            q=v
            while q not in chosen:C.add(q);q=P[q]
        if len(C)+len(chosen)-1>z:return False
    return True
def cap(A,U):
    b=len(U);l=sum(sum(w in U for w in A[u])==1 for u in U)
    if b<=2:return b
    if l==2:return b+int(b in (3,5,7) and all(len(z)!=2 or z[0]==z[1] for z in ([s for w,s in A[u].items() if w in U] for u in U)))
    if l==3 and b>=5:return b+1
    return min(K.C[b],3*(b+l)//2-3)
def hunt(A):
    S=K.spectrum(A)
    if not S:return 'empty',0,[],0
    H=[u for u,a in enumerate(A) if len(a)>1]
    jobs=[]
    for u in H:
      for s in (-1,1):
         n=sum(q==s and len(A[v])==1 for v,q in A[u].items())
         if n:jobs.append((u,s,n))
    J=list(K.subsets(jobs));loom=min(S);hium=37-max(S)
    if cap(A,set(H))<=38 and all(not testHall(A,H,x,bounds(H,set(),0,0,loom,hium)) for x in J):
        return 0,0,H,38
    sets=[]
    for b in range(len(H),1,-1):
      for raw in combinations(H,b):
         U=set(raw)
         if sum(v in U for u in U for v in A[u])!=2*(b-1):continue
         sets.append((cap(A,U),U))
    for s in (-1,1):
      D=sorted(S if s==-1 else [37-v for v in S])
      for i in range(1,len(D)):
       a,d,b=D[i-1],D[i],D[-1]
       if 38*a>=703:break
       g=(703-38*a+b-a-1)//(b-a)
       for c,U in sets:
         if c>g:continue
         # Without any improved leaf anchor, this can help only deadlines.
         if min(loom,hium)>=len(H)-1 and sum(u in U and z==s for u,z,n in jobs)<2:continue
         B=bounds(H,U,s,d,loom,hium)
         if not schedule(A,H,U,B):continue
         if all(not testHall(A,H,x,B) for x in J):
            return s,d,sorted(U),g
    return None
if __name__=='__main__':
 P=Path(sys.argv[1]);F={};D=Counter()
 for z in map(json.loads,Path(sys.argv[2]).read_text().splitlines()):
    l,j,m=z['leaf'],z['global_shape'],z['m']
    if l not in F:F[l]=(P/f'SK{l}.txt').read_text().splitlines()
    passed=hunt(K.tree(F[l][j],m));D[bool(passed)]+=1
    print(l,j,m,passed,flush=True)
 print('TOTAL',dict(D))
