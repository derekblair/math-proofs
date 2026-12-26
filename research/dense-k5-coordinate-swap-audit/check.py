import itertools as I,random,math
R=random.Random(4054328)

def mask_eval(q,t,weight):
 D=list(I.product(range(q),repeat=t));N=len(D)
 def E(i,j,a,b):return weight[i,j][a][b]
 def K4(a,b,c,d):
  return E(0,1,a,b)*E(0,2,a,c)*E(0,3,a,d)*E(1,2,b,c)*E(1,3,b,d)*E(2,3,c,d)
 ref=sum(K4(a,b,c,d)*E(0,4,a,e)*E(1,4,b,e)*E(2,4,c,e)*E(3,4,d,e)
         for a,b,c,d,e in I.product(range(N),repeat=5))
 ix={d:i for i,d in enumerate(D)}
 out=0
 for m1,m2 in I.product(range(1<<t),repeat=2):
  X,Y={},{ }
  for i,S,H in [(0,m1,X),(1,m2,Y)]:
   j=i+2
   for a,c in I.product(range(N),repeat=2):
    aa,cc=D[a],D[c]
    if any(aa[k]==cc[k] and not(S>>k&1) for k in range(t)):continue
    sets=[[(aa[k],1)] if S>>k&1 else [(cc[k],1),(aa[k],-1)] for k in range(t)]
    H[a,c]=[sum(math.prod(ss)*E(j,4,ix[ww],e) for row in I.product(*sets)
                  for ww,ss in [tuple(zip(*row))])*E(i,4,a,e) for e in range(N)]
  s=sum(K4(a,b,c,d)*sum(x*y for x,y in zip(xs,ys)) for (a,c),xs in X.items() for (b,d),ys in Y.items())
  # Independently check the signs and coordinates from the column-wise
  # expansion at individual term level, without cached orientation sums.
  if N<=4:
   def K(a,c,ap,cp,mask):
    r=1
    for k in range(t):
     a0,c0,p0,r0=D[a][k],D[c][k],D[ap][k],D[cp][k]
     r*=int(a0==r0 and c0==p0) if mask>>k&1 else int(a0==p0 and c0==r0)-int(a0==r0 and c0==p0)
    return r
   Z=0
   for a,b,c,d in I.product(range(N),repeat=4):
    w=K4(a,b,c,d)
    if not w:continue
    for ap,cp,bp,dp in I.product(range(N),repeat=4):
     k=K(a,c,ap,cp,m1)*K(b,d,bp,dp,m2)
     if k:Z+=k*w*sum(E(0,4,a,e)*E(1,4,b,e)*E(2,4,cp,e)*E(3,4,dp,e) for e in range(N))
   assert s==Z
  out+=s
 assert ref==out
for q,t,c in [(2,1,20),(2,2,12),(3,1,15),(3,2,5)]:
 n=q**t
 for _ in range(c):
  W={(i,j):[[R.choice((-2,-1,0,1,2)) for _ in range(n)] for _ in range(n)] for i in range(5) for j in range(i+1,5)}
  mask_eval(q,t,W)
print('52 signed literal polynomial checks plus every mask term <=4 labels')
for q in (2,3,4,8,16,32,64,256,65536):
 p=q**(-7/16)/(1-1/q+q**(-7/16))
 e=4+2*math.log(1-1/q+q**(-7/16),q)
 assert e>4
 print('balanced direct charging:',q,f'{p:.8f}',f'{e:.8f}')
