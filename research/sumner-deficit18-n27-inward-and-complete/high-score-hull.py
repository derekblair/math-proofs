from math import comb
caps={2:2,3:4,4:6,5:8,6:10,7:12,8:14,9:16,10:18,11:21,12:22,13:24,14:26,15:28,16:31,17:41}
def U(b,l):
 if b==1:return 1
 if l>=b:l=b-1
 c=min(caps[b],3*(b+l)//2-2)
 if b==13 and l<=4:c=min(c,22)
 if b==12 and l<=5:c=min(c,20)
 if b==11 and l<=6:c=min(c,19)
 if l<=3 and b>=5:c=min(c,b+1)
 if l==2:c=min(c,b+(b in (3,5,7)))
 if b==17:c=min(c,max(32,64-2*l))
 return c
M=[(11,10,7,11,38),(11,11,6,9,40),(12,11,6,9,40),(12,12,5,7,42),(13,12,5,7,42),(13,13,4,5,44),(14,13,4,5,44),(13,14,3,3,46),(14,14,3,3,46),(15,14,3,3,46),(14,15,2,2,48),(15,15,2,2,48),(16,15,2,2,48),(14,16,1,1,50),(15,16,1,1,50),(16,16,1,1,50),(17,16,1,1,50)]
def solve(b,e,r,r64,Q,m,k,l):
 D=Q*m-comb(Q,2);a0=25
 def F(a):
  if a>=U(b,l):return 100
  return max([max(a-U(b-t,l),2*(a-U(b-t,l)+1-t)) for t in range(m-33,min(Q-2-m,l-1)+1) if a>=U(b-t,l)]+[-1])
 f=[];pops=0
 for K in range(D//(m-k)+1):
  if K<=F(m):continue
  h=Q-K
  Y=[]
  for z in range(m+1):
   a=m-z
   c=K if a<a0 else K-F(a)-1
   if c<0:continue
   while len(Y)>=2 and (Y[-1][1]-Y[-2][1])*(z-Y[-1][0])<=(c-Y[-1][1])*(Y[-1][0]-Y[-2][0]):
    Y.pop()
   Y.append((z,c))
  for R in range(D-(m-k)*K+1):
   arcs=m*K-D+R-comb(K,2)
   if not(0<=arcs<=K*h):continue
   if not h*Y[0][0]<=R<=h*Y[-1][0]:continue
   pops+=1
   if R==h*Y[-1][0]:num=h*Y[-1][1];den=1
   else:
    for (a,u),(c,w) in zip(Y,Y[1:]):
     if h*a<=R<h*c:
      den=c-a;num=h*u*den+(w-u)*(R-h*a)
      break
   if num>=den*arcs:f.append((b,e,Q,m,k,l,K,R))
 return f,pops
F=[]
for Q in (50,51):
 for m in range(34,40):
  for l in range(2,17):
   if U(17,l)>m:
    f,test=solve(17,16,1,1,Q,m,15,l);F+=f
    print(Q,m,l,len(f))
from collections import Counter
print(Counter((Q,m,l) for b,e,Q,m,k,l,K,R in F))

assert Counter((Q,m,l) for b,e,Q,m,k,l,K,R in F)=={(50,34,8):155,(51,34,8):49}
