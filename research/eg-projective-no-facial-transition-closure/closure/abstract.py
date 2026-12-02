from itertools import product,combinations
def hit(d,m):return any(d+m<=L<=d+2*m for L in (8,16,32))
for k,extra in ((5,False),(6,False),(6,True)):
 E=sorted({tuple(sorted((i,(i+1)%k))) for i in range(k)}|({(0,2)} if k==5 else {(0,2),(3,5)})|({(1,4)} if extra else set()))
 adj=[{b if a==i else a for a,b in E if i in (a,b)} for i in range(k)]
 def tree(M,Q):
    if len(Q)!=len(M)-1:return False
    seen={min(M)}
    while True:
     old=len(seen)
     seen|={b if a in seen else a for a,b in Q if a in seen or b in seen}
     if len(seen)==old:return seen==M
 C=[]
 for i in range(2,k+1):
  for S in combinations(range(k),i):
   M=set(S);Q=[e for e in E if set(e)<=M]
   if tree(M,Q):C.append((S,Q))
 out=[]
 for T in product((1,2),repeat=k):
  if any(T[a]+T[b]==2 for a,b in E):continue
  for A in product(*((0,1) if T[a]+T[b]==4 else (0,) for a,b in E)):
   if any(sum(t for e,t in zip(E,A) if v in e)>T[v] for v in range(k)):continue
   X=dict(zip(E,A))
   def et(v,w):return X[tuple(sorted((v,w)))]
   if any(hit(6*len(S)+2,sum(T[i] for i in S)-sum(X[e] for e in Q)) for S,Q in C):continue
   ok=True
   for v in range(k):
    if T[v]!=2 or len(adj[v])!=3:continue
    P=[(a,b) for a,b in combinations(adj[v],2) if tuple(sorted((a,b))) in X];assert len(P)==1
    a,b=P[0];c=next(iter(adj[v]-{a,b}))
    x,y,t,s=et(v,a),et(v,b),et(v,c),et(a,b)
    if T[a]+T[b]==3:
      if not(x+y==1 and s==0 and (T[c]==2 or t==0)):ok=False
    elif T[c]==1:
      if (x+y,t,s)!=(0,0,1):ok=False
    elif (t,x+y+s)!=(1,1):ok=False
   if ok:out.append((T,dict(zip(E,A))))
 if k==5:
  assert out==[((2,2,2,2,2),{(0,1):0,(0,2):1,(0,4):1,(1,2):0,(2,3):1,(3,4):0})]
 else: assert not out
 print("Cycle size",k,"optional long chord",int(extra),"abstract survivors",len(out))
