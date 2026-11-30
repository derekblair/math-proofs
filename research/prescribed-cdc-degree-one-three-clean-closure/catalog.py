from itertools import product
D=(1,2,3); B=(0,1)
E=((1,0,0,0,1,0,0,0,1),(0,1,1,0))
def add(S,x):
 R,C=S
 RR=[];CC=[]
 for a,b in product(D,repeat=2):
    h=0
    for c in D:
     if c==b:continue
     shift=((c^b)>>1)*x
     for p in B:
      if (R[3*(a-1)+c-1]>>p)&1:h|=1<<(p^shift)
    RR.append(h)
 for p,q in product(B,repeat=2):
    CC.append(min(3,min(C[2*p+c]+(c!=x)+(c!=q) for c in B)))
 return tuple(RR),tuple(CC)
def bucket(R):
 idx=tuple(x>0 for x in R)
 if idx==tuple(a==b for a,b in product(D,repeat=2)):return 0
 if idx==tuple(a!=b for a,b in product(D,repeat=2)):return 1
 assert all(idx);return 2
def prune(S):
 S=set(S)
 return sorted((R,C) for R,C in S if not any((P,Q)!=(R,C) and all(p&r==p for p,r in zip(P,R)) and all(q>=c for q,c in zip(Q,C)) for P,Q in S))
def join(a,b):
 L,LC=a;R,RC=b
 RR=[]
 for x,y in product(D,repeat=2):
    v=0
    for k,n in ((2,3),(3,2)):
     zl=L[3*(x-1)+k-1];zr=R[3*(n-1)+y-1]
     for i,j in product(B,repeat=2):
      if (zl>>i)&1 and (zr>>j)&1:v|=1<<(i^j)
    RR.append(v)
 CC=tuple(min(3,min(LC[2*x+t]+RC[2*t+y]+(t!=p) for t in B)) for p,x,y in product(B,repeat=3))
 return tuple(RR),CC
def main():
 W=[E];S={E}
 for x in W:
    for t in B:
     y=add(x,t)
     if y not in S:S.add(y);W.append(y)
 W0=[[w for w in W if bucket(w[0])==b] for b in range(3)]
 J1=[join(E,E)]
 J2=[join(a,b) for a,b in product(W,W) if (a,b)!=(E,E)]
 N=list(map(prune,W0)); M=[[],prune(J1),prune(J2)]
 print('states',list(map(len,W0)),list(map(len,N)),list(map(len,M)))
 return N,M
if __name__=='__main__':main()
