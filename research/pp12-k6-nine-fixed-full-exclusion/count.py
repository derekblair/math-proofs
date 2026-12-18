from f9 import *
from collections import Counter
import contextlib,io,os
STAR=[I[0,i]for i in V[1:]]
CUT=[sum(1<<I[e]for e in E if i in e)for i in V[1:]]
D=[z for z in range(32768)if all(not(z>>e&1)for e in STAR)]
def mask(X):return sum(1<<I[e]for e in X)
def subst(z,T):
 a=0
 while z:
    b=z&-z;z^=b;a^=T[b.bit_length()-1]
 return a
def branch(S,C,CE):
 nc=len(C);start=C[-1][0]
 cuts=[c+((i==start and nc==2)<<15)for i,c in zip(V[1:],CUT)]
 dup=[mask(M[i][1])for i in set(S)if S.count(i)==2]
 ds=[0]
 for d in dup:ds+=[z^d for z in ds]
 def fix(z):
    for i,w in zip(STAR,cuts):
       if z>>i&1:z^=w
    return z
 assert len({fix(x)for x in ds})==len(ds)
 def canon(z):return min(fix(z^x)for x in ds)
 O={e:[j for j,i in enumerate(S)if e in M[i][1]]for e in E}
 assert all(len(L)==2-int(e in CE)for e,L in O.items())
 cc=[mask(edges((c,)))for c in C]
 D0={canon(z|(ph<<15))for z in D for ph in range(nc)if all((z&m).bit_count()%2==len(c)%2 for c,m in zip(C,cc))}
 assert len(D0)==512//len(ds)
 def phases(z):
    B={}
    for i,L in enumerate(C):
       a=z>>15&1 if i else 0
       B[L[0]]=a
       for j,k in zip(L,L[1:]):
          a^=(z>>I[tuple(sorted((j,k)))]&1)^1
          B[k]=a
    return B
 nx={u:v for L in C for u,v in zip(L,L[1:]+L[:1])}
 def maps(p):
    ip=[p.index(i)for i in V]
    T=[];off=0
    for i,e in enumerate(E):
        t=tuple(sorted(p[u]for u in e));T.append(1<<I[t])
        if e in CE:continue
        i0=S[O[e][0]]
        L,F=M[i0]
        j0=ID[tuple(sorted(p[u]for u in L)),tuple(sorted(tuple(sorted(p[u]for u in e2))for e2 in F))]
        if j0!=S[O[t][0]]:off^=1<<I[t]
    rs=[ip[u]for u in (0,start)]
    rv=[p[nx[i]]!=nx[p[i]]for i in rs]
    return T,off,rs,rv
 def image(z,T,off,rs,rv):
    x=subst(z&32767,T)^off
    if nc==2:
       a=phases(z)
       x|=(a[rs[0]]^a[rs[1]]^rv[0]^rv[1])<<15
    return canon(x)
 def expand(z):
    t=phases(z)
    F=[tuple(sorted(tuple(sorted((2*u+t[u],2*v+(1^t[v]))))for L in C for u,v in zip(L,L[1:]+L[:1])))]
    F.append(tuple(sorted((u^1,v^1) if u//2< v//2 else (v^1,u^1) for u,v in F[0])))
    for k,i in enumerate(S):
      L,G=M[i];R=[(2*u,2*u+1)for u in L]
      for u,v in G:
         b=(z>>I[u,v]&1)^( (u,v) in CE or k!=O[u,v][0])
         R.extend(((2*u,2*v+b),(2*u+1,2*v+(b^1))))
      F.append(tuple(sorted(R)))
    assert sorted(e for T in F for e in T)==list(combinations(range(12),2))
    return tuple(sorted(F))
 return D0,maps,image,expand
def run(ids):
 nt=0
 for k,(tag,C,CE,S,H,o) in enumerate(types9()):
    D,maps,image,expand=branch(S,C,CE)
    A=[maps(p)for p in H];hist=Counter();free=[]
    while D:
       z=min(D);O={image(z,*g)for g in A}
       assert O<=D and z in O and len(A)%len(O)==0
       D-=O;t=len(A)//len(O);hist[t]+=1
       if t==1:free.append(z)
    print(k,tag,o,len(H),tuple(sorted(len(M[i][0])for i in S if M[i][0])),dict(sorted(hist.items())),file=sys.stderr)
    nt+=len(free)
    if k in ids:
       for z in free:print(k,*(u for F in expand(z)for e in F for u in e))
 print('free total',nt,file=sys.stderr)
if __name__=='__main__':
 ids=set()
 for k,(tag,C,CE,S,H,o) in enumerate(types9()):
    if tag!=0 or sorted(len(M[i][0])for i in S if M[i][0])!=[2,2,2]:continue
    Ls=[M[i][0] for i in S if M[i][0]]
    if (sorted(min(delta,6-delta) for u,v in Ls for delta in [abs(C[0].index(u)-C[0].index(v))])in ([1,1,1],[1,1,3],[2,2,3])):ids.add(k)
 assert ids=={11,26,31,40,43,46,54,59,61,75,91,101,118,145,156,157,162,176,5,10,15,24,30,33,37,41,44,50,52,58,60,65,71,73,97,100,103,108,113,119,123,140,142,146,149,158,163,164,167,171,173,177,179,7,13,21,25,35,39,48,56,63,70,74,83,88,92,95,110,112,114,116,121,122,130,132,136,143,148,153,161,170,174}
 run(ids)
