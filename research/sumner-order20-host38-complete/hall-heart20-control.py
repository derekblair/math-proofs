#!/usr/bin/env python3
"""Independent necessary Hall-failure test for any fixed greedy heart."""
from pathlib import Path
from collections import Counter
import json,sys
n=20
C=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36]
def tree(line,mask):
    E=list(map(int,line.split()));A=[{} for _ in range(n)]
    assert len(E)==2*(n-1)
    for j,(u,v) in enumerate(zip(E[::2],E[1::2])):
        if not mask>>j&1:u,v=v,u
        A[u][v]=1;A[v][u]=-1
    return A
def comp(A,u,p):
    V={u}
    for v in A[u]:
        if v!=p:V|=comp(A,v,u)
    return V
def capacity(A,u,p):
    V=comp(A,u,p);b=len(V);l=sum(sum(w in V for w in A[v])==1 for v in V)
    if b<=2:return b,b
    if l==2:return b,b+int(b in (3,5,7))
    if l==3 and b>=5:return b,b+1
    return b,min(C[b],3*(b+l)//2-3,
                 22 if b==13 and l<=4 else 100,
                 20 if b==12 and l<=5 else 100,
                 19 if b==11 and l<=6 else 100)
def spectrum(A):
    denied=set()
    for u in range(n):
        def need(s):
            jobs=[]
            for v,t in A[u].items():
                if t==s:
                    b,c=capacity(A,v,u);jobs.append((c-b,b))
            used=out=0
            for q,b in sorted(jobs,reverse=True):
                used+=b;out=max(out,used+q)
            return out
        denied.update(range(need(-1),38-need(1)))
    return sorted(set(range(38))-denied)
def subsets(xs):
    for m in range(1,1<<len(xs)):
        yield [x for i,x in enumerate(xs) if m>>i&1]
def mayfail(A,H,bs,lo,hi,root=None,sign=0,dRole=19):
    # Selected pool anchors must be distinct.
    U={u:s for u,s,_ in bs}
    if len(U)<len(bs):return False
    d=sum(k for _,_,k in bs)
    need={u:max(0,(max(lo if s==-1 else hi,dRole) if u==root and s==sign else (lo if s==-1 else hi))-d+1) for u,s in U.items()}
    free=[]
    for j,u in enumerate(H):
        for v in H[j+1:]:
            x,y=U.get(u,0),U.get(v,0)
            if not x and not y:continue
            if v in A[u]:
                if A[u][v]==x:need[u]-=1
                if A[v][u]==y:need[v]-=1
            elif x and x==y:
                free.append((u,v))
            else:
                if x:need[u]-=1
                if y:need[v]-=1
    P=[u for u in U if need[u]>0]
    for S0 in subsets(P):
        S=set(S0)
        if sum(need[u] for u in S)>sum(u in S or v in S for u,v in free):
            return False
    return True
def run(A):
    S=spectrum(A)
    if not S:return None,0,None,0
    lo,hi=min(S),37-max(S)
    H=[u for u in range(n) if len(A[u])>1]
    if min(lo,hi)<len(H)-1:return S,-1,None,0
    jobs=[]
    for u in H:
        for s in [-1,1]:
            a=sum(t==s and len(A[v])==1 for v,t in A[u].items())
            if a:jobs.append((u,s,a))
    B=list(subsets(jobs))
    candidates=[(None,0)]+[(u,s) for u,s,_ in jobs]
    blocks=len(B)+1; chosen=None
    for root,sign in candidates:
        value=sum(mayfail(A,H,b,lo,hi,root,sign) for b in B)
        if value<blocks:blocks,chosen=value,(root,sign)
        if not value:break
    return S,blocks,chosen,len(B)
if __name__=='__main__':
  l,path=sys.argv[1:3]
  SH=Path(f'SK{l}.txt').read_text().splitlines()
  done=Counter()
  for r in map(json.loads,Path(path).read_text().splitlines()):
    i,m=r['i'],r['m']
    s,b,role,total=run(tree(SH[i],m))
    print(i,m,'score',s,'possibly obstructed subsets',b,'role',role,'subsets',total)
    done[b==0]+=1
  print(dict(done))
  if len(sys.argv)>3 or __import__("os").environ.get("REQUIRE-CLOSURE"):
    assert not done[False]
