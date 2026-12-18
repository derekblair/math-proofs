from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
import json
from catalog import main
from check import good
D=(1,2,3)
B=(0,1)
MASKX=[[0]*4 for i in range(4)]
for a,b in product(range(4),repeat=2):
    for x,y in product(B,repeat=2):
      if a>>x&1 and b>>y&1:MASKX[a][b]|=1<<(x^y)
def recops(E,typ,at):
    inc={}
    for i,(a,b) in enumerate(E):
        inc.setdefault(a,[]).append((b,i,0));inc.setdefault(b,[]).append((a,i,1))
    # Take the rare-tag shaft itself out, treating the rest as a forest rooted at its ends.
    u,v=E[at]
    cc=[]
    for q in product(B,repeat=4):cc.append((0,)*6+q)
    def cp(C):
      for p in B:
        poss=False
        for z in cc:
          val=C[at][1][4*p+2*z[u]+z[v]]
          if val>=3:continue
          for i,(x,y) in enumerate(E):
              if i!=at:
                val+=C[i][1][2*z[x]+z[y]]
                if val>=3:break
          if val<3:return False
      return True
    def permits(h,k,T):return h==k if T==0 else h!=k if T==1 else True
    def lists(a,p,c):
      kid=[(y,i,s) for y,i,s in inc[a] if y!=p]
      if not kid:
         yield ([0]*9,{a:c})
         return
      d=[j for j in D if j!=c]
      for d0,d1 in (d,d[::-1]):
         rs=[]
         for (y,i,s),k in zip(kid,(d0,d1)):
          rr=[]
          for h in D:
           if not permits(k,h,typ[i]):continue
           for slots,leaf in lists(y,a,h):
             v=slots[:]; v[i]=3*((h if s else k)-1)+(k if s else h)-1
             rr.append((v,leaf))
          rs.append(rr)
         for (A,x),(Z,y) in product(*rs):
          yield ([max(a,b) for a,b in zip(A,Z)],x|y)
    P=[]
    for h,k in product(D,repeat=2):
        for (A,x),(Z,y) in product(lists(u,v,h),lists(v,u,k)):
            Y=x|y
            if len(Y)!=6 or not rg(tuple(Y[j] for j in range(6))):continue
            V=[max(a,b) for a,b in zip(A,Z)]
            V[at]=3*(h-1)+k-1
            P.append(tuple(V))
    P=sorted(set(P))
    def test(S):
      if not cp(S):return 'cut'
      R=[x[0] for x in S]
      J=tuple(i for i in range(9) if typ[i])
      for w in P:
        a=1
        for i in J:
           a=MASKX[a][R[i][w[i]]]
           if a==0:break
        if a&2:return 'good'
      return 'hard'
    return test,len(P)
rg=lru_cache(None)(good)
if __name__=='__main__':
 N,M=main(); tot=Counter()
 for ii,(text,typ) in enumerate(json.loads(Path('riskyflags.json').read_text())):
    E=[tuple(map(int,q.split(','))) for q in text]
    counter=Counter()
    for at,x in enumerate(typ):
      if not x: continue
      test,n=recops(E,typ,at)
      S=[N[z] if i!=at else M[z] for i,z in enumerate(typ)]
      for C in product(*S):
        k=test(C);counter[k]+=1
        if k=='hard':
          print('HARD',ii,E,typ,at,C,flush=True);raise SystemExit(2)
    tot[typ.count(2),'cut']+=counter['cut']
    tot[typ.count(2),'good']+=counter['good']
    if ii%5==0: print(ii,dict(counter),flush=True)
 print('exact counts',sorted(tot.items()))
