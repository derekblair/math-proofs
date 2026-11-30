from f9 import *
def mask(T):return sum(1<<I[e]for e in T)
def flip(F):
 return tuple(sorted(tuple(sorted((u^1,v^1)))for u,v in F))
def move(F,p):
 s=[2*p[i//2]+i%2 for i in range(12)]
 return [tuple(sorted(tuple(sorted((s[v],s[w])))for v,w in M0))for M0 in F]
def engine(C,CE,S):
 R0=[mask(M[i][1])for i in set(S)if S.count(i)==2];DD=[0]
 for x in R0:DD+=[a^x for a in DD]
 CEs=set(CE);cc=[mask(edges((c,)))for c in C]
 ST=[(i,I[tuple(sorted((i,2)))])for i in V if i!=2]
 cuts={i:mask(e for e in E if i in e)for i,_ in ST}
 def gauge(z):
    t=0
    for i,e in ST:
       if z>>e&1:z^=cuts[i];t^=1<<i
    if len(C)==2:z^=((t&9).bit_count()%2)<<15
    return z
 assert len({gauge(x)for x in DD})==len(DD)
 def canonical(z):return min(gauge(z^d)for d in DD)
 def extract(F):
    inv=[M0 for M0 in F if M0==flip(M0)]
    pair=[M0 for M0 in F if M0!=flip(M0)]
    assert len(inv)==9 and len(pair)==2 and flip(pair[0])==pair[1]
    z=0;out={}
    for a,b in pair[0]:
       e=(a//2,b//2);assert e in CEs
       z|=((a^b)&1)<<I[e];out[e]=(a&1,b&1)
    if len(C)==2:
       z|=(out[0,1][0]^out[3,4][0])<<15
    W=collections.defaultdict(list)
    for P0 in inv:
       A=tuple(sorted(a//2 for a,b in P0 if a//2==b//2))
       T=tuple(sorted({(a//2,b//2)for a,b in P0 if a//2!=b//2}))
       b=0
       for a,c in P0:
          if a//2!=c//2:b|=((a^c)&1)<<I[a//2,c//2]
       W[ID[A,T]].append(b)
    assert tuple(sorted(i for i,L in W.items()for _ in L))==S
    seen=set(CE)
    for i in sorted(W):
       for e in M[i][1]:
          if e not in seen:z|=W[i][0]&(1<<I[e]);seen.add(e)
    return canonical(z)
 def expand(z):
    A=[]
    for k,L in enumerate(C):
       h=z>>15&1 if k else 0
       for v,w in zip(L,L[1:]+L[:1]):
          e=tuple(sorted((v,w)))
          b=h^(z>>I[e]&1)
          A.append(tuple(sorted((2*v+h,2*w+b))))
          h=1^b
    A=tuple(sorted(A))
    F=[A,flip(A)];seen=set(CE)
    for i in S:
       L,T=M[i];W=[(2*u,2*u+1)for u in L]
       for u,v in T:
          t=(z>>I[u,v]&1)^((u,v) in seen)
          W.extend(((2*u,2*v+t),(2*u+1,2*v+(1^t))))
       F.append(tuple(sorted(W)));seen.update(T)
    assert sorted(e for R in F for e in R)==list(combinations(range(12),2))
    return F
 D={canonical(z|(t<<15))for z in range(32768) if all(not(z>>e&1)for _,e in ST)
     and all((z&m).bit_count()%2==len(c)%2 for c,m in zip(C,cc))for t in range(len(C))}
 assert len(D)==512//len(DD)
 return D,expand,extract
def run(path):
 R=collections.defaultdict(list)
 for l in open(path):
    k,*r=map(int,l.split())
    F=[tuple(zip(r[i:i+12:2],r[i+1:i+12:2]))for i in range(0,132,12)]
    assert sorted(e for M0 in F for e in M0)==list(combinations(range(12),2))
    R[k].append(F)
 for k,(tag,C,CE,S,H,o) in enumerate(types9(alt=True)):
    if tag!=0 or sorted(len(M[i][0])for i in S if M[i][0])!=[2,2,2]:continue
    Ls=[M[i][0] for i in S if M[i][0]]
    if not (sorted(min(delta,6-delta) for u,v in Ls for delta in [abs(C[0].index(u)-C[0].index(v))])in ([1,1,1],[1,1,3],[2,2,3])):continue
    assert k in (11,26,31,40,43,46,54,59,61,75,91,101,118,145,156,157,162,176,5,10,15,24,30,33,37,41,44,50,52,58,60,65,71,73,97,100,103,108,113,119,123,140,142,146,149,158,163,164,167,171,173,177,179,7,13,21,25,35,39,48,56,63,70,74,83,88,92,95,110,112,114,116,121,122,130,132,136,143,148,153,161,170,174)
    D_x,expand,extract=engine(C,CE,S)
    free={};hist=collections.Counter()
    while D_x:
       z=min(D_x);P0=expand(z)
       O={extract(move(P0,p))for p in H}
       assert O<=D_x and z in O and len(H)%len(O)==0
       D_x-=O;t=len(H)//len(O);hist[t]+=1
       if t==1:
          for u in O:free[u]=z
    ids=[free[extract(F)]for F in R[k]]
    assert len(ids)==len(set(ids)) and set(ids)==set(free.values())
    print(k,tag,len(ids),dict(sorted(hist.items())))
    R.pop(k)
 assert not R
if __name__=='__main__':run(sys.argv[1])
