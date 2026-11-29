from itertools import combinations, permutations, product
from random import Random
INF=10**12
def subsets(a,k): return combinations(sorted(a),k)
def connected(D,a):
    bal=[0]*a
    ng=[set() for _ in bal]
    for i,j in D:
        bal[i]+=1;bal[j]-=1;ng[i].add(j);ng[j].add(i)
    if any(bal) or not D:return False
    done={D[0][0]}
    for _ in bal: done |= set.union(*(ng[i] for i in done))
    return all(i in done for i,j in D)

def oracle(p,m,F,K,W,O):
    a=len(F[0]); n=p+m
    def w(i,j):
        if i>=p or j>=p:return W[i][j]
        return min(O.get((i,j),INF),*(F[i][l]+K[l][j] for l in range(a)))
    return min(sum(w(x,y) for x,y in zip((0,)+v,v+(0,))) for v in permutations(range(1,n)))

def solve(p,m,F,K,W,O,L):
    U=set(range(p));R=set(range(p,p+m));a=len(F[0]);best=INF
    def w(i,j):
        if i in R or j in R:return W[i][j]
        return O.get((i,j),INF)
    # Enumerate endpoint-cut covers, then exceptional chains and exact ports.
    for d in range(min(p,m)+1):
      for Et in subsets(U,d):
       E=set(Et)
       for s in range(min(p-d,(L+1)*m-d)+1):
        for Ct in subsets(U-E,s):
         C=set(Ct); A=U-E-C
         if not d:
          if m and not A:
           best=min(best,min(sum(w(x,y) for x,y in zip((0,)+v,v+(0,))) for v in permutations(range(1,p+m))))
           continue
          if m:continue
         for Tt in subsets(R,d):
          T=set(Tt)
          for word in permutations(R|C):
           pair=[];val=0;cur=Et[0] if E else None
           for y in word:
            if cur is None:break
            val+=w(cur,y);cur=y
            if y in T:
             pair.append(y);cur=Et[len(pair)] if len(pair)<d else None
           else:
            if len(pair)!=d or val>=INF:continue
            # Each A identity gets distinct incoming overlay tail, T slot, or port.
            for ins in product(*(tuple(range(a))+tuple(a+u for u in A if (u,v) in O)+tuple(a+y for y in T) for v in sorted(A))):
             high=[u-a for u in ins if u>=a]
             if len(set(high))!=len(high) or not T<=set(high):continue
             suc={i-a:v for v,i in zip(sorted(A),ins) if i>=a}
             starts=[(i,v) for v,i in zip(sorted(A),ins) if i<a]
             def follow(v):
              total=0
              while v in suc:
               total+=O[v,suc[v]];v=suc[v]
              return v,total
             toks=[]
             for i,v in starts:
              z,c=follow(v);toks.append((i,z,K[i][v]+c))
             for j,y in enumerate(pair):
              v=suc[y];z,c=follow(v);toks.append((None,z,W[y][v]+c))
             for end in product(range(a),repeat=len(toks)):
              for ent in product(range(a),repeat=d):
               D=[];cost=val;ei=0
               for (i,z,c),v in zip(toks,end):
                if i is None:
                 i=ent[ei];c+=K[i][Et[ei]];ei+=1
                D.append((i,v));cost+=c+F[z][v]
               if cost<best and connected(D,a):best=cost
    return best

def main():
 r=Random(3251);n=0
 for p,m in [(2,0),(3,0),(4,0),(1,1),(2,1),(3,1),(4,1),(2,2),(3,2),(4,2),(5,1),(5,2)]:
  for step in range(22):
   a=r.randrange(1,3);L=r.randrange(1,3)
   F=[[r.randrange(-4,5) for _ in range(a)] for _ in range(p)]
   K=[[r.randrange(-4,5) for _ in range(p)] for _ in range(a)]
   W=[[r.randrange(-5,6) for _ in range(p+m)] for _ in range(p+m)]
   rank=[r.randrange(L+1) for _ in range(p)]
   O={(x,y):min(F[x][i]+K[i][y] for i in range(a))-r.randrange(1,7) for x in range(p) for y in range(p) if rank[x]<rank[y] and r.randrange(3)}
   x=oracle(p,m,F,K,W,O);y=solve(p,m,F,K,W,O,L)
   assert x==y,(p,m,F,K,W,O,L,x,y)
   n+=1
 print(n,'signed exact tour comparisons')
if __name__=='__main__':main()
