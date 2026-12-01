from math import comb
def cnt(Q,m,k):return (Q*m-comb(Q,2))//(m-k)
U={8:16,9:18,10:19,11:21,12:22,13:24,14:26,15:28,16:31}
def cap(b,l):
 c=min(U.get(b,999),3*(b+l)//2-2)
 if b==12 and l<=5:c=min(c,20)
 if b==11 and l<=6:c=min(c,19)
 return c

def chk(Q,m,k,l):
 D=Q*m-comb(Q,2)
 def F(a):
  if a>=min(39,3*(17+l)//2-2):return 100
  return max(max(a-cap(17-t,min(l,17-t-1)),2*(a-cap(17-t,l)+1-t)) for t in range(1,min(9,l-1)+1) if a>=cap(17-t,l))
 f=[]
 for K in range(D//(m-k)+1):
  if K<=F(m):continue
  h=Q-K
  Y=[]
  for z in range(m+1):
   a=m-z
   c=K if a<28 else K-F(a)-1
   if c<0:continue
   while len(Y)>=2 and (Y[-1][1]-Y[-2][1])*(z-Y[-1][0])<=(c-Y[-1][1])*(Y[-1][0]-Y[-2][0]):
    Y.pop()
   Y.append((z,c))
  for R in range(D-(m-k)*K+1):
   arcs=m*K-D+R-comb(K,2)
   if arcs<0 or arcs>K*h:continue
   if not h*Y[0][0]<=R<=h*Y[-1][0]:continue
   if R==h*Y[-1][0]:
    num=h*Y[-1][1];den=1
   else:
    for (a,b),(c,e) in zip(Y,Y[1:]):
     if h*a<=R<h*c:
      den=c-a;num=h*b*den+(e-b)*(R-h*a)
      break
   if num>=den*arcs:f.append((Q,m,k,l,K,R))
 return f
out=[]
for l in range(2,17):
 for Q in (56,57):
  k=15 if Q==56 else 16
  for m in range(28,min(41,3*(17+l)//2-2)):
   f=chk(Q,m,k,l)
   if f:print(l,Q,m,len(f),f[:2]);out+=f
want=[(56,30,15,5,8,R) for R in range(18,21)]+[(56,30,15,5,9,R) for R in range(6)]
assert out==want,out
assert [6-j//2 for j in (6,7,8)]==[3,3,2]
print('only coarse residuals',out)
# Direct high-m fallback uses both the Ai-Lian non-bi bound 64-2*l and bi cap32.
literal39=[l for l in range(2,17) if min(41,3*(17+l)//2-2,max(32,64-2*l))>39]
assert literal39==[11,12]
for Q,k in (56,15),(57,16):
 assert cnt(Q,39,k)<=2*(39-16+1-9)
 assert Q-1-39==(16 if Q==56 else 17)
assert min(41,3*(17+11)//2-2)==40 and all(max(32,64-2*l)<=40 for l in range(12,17))
assert cnt(54,30,14)==11 and [9-j//2 for j in (9,10)]==[5,4]
print('D18-N30-B17-SCORE-REPAIR-CONTROL-PASS')

