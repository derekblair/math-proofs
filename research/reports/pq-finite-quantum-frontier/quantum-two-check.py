from fractions import Fraction as F
p=F(2,3);q=1-p;s=F(1,8)
M=[F(1,2),1-s,s,F(1,2)]
assert [1-M[j] for j in range(4)]==[M[j] for j in (0,2,1,3)]
A=p*(p*M[0]+q*M[2]); B=q*(p*M[1]+q*M[3])
assert A==B==F(1,4) and A-B==0
assert (p-q)**2==F(1,9)
for d in range(2,81):
 for i in range((d+1)//2,d):
  p=F(i,d);q=1-p
  s=F(1,2)-(2*p-1)/(4*p*q)
  assert (s>=0)==(2*p*p<=1)
  s=max(0,s)
  A=p*(p/2+q*s);B=q*(p*(1-s)+q/2)
  assert A+B==F(1,2)
  assert 4*A*B==(F(1,4) if 2*p*p<=1 else p*p*(1-p*p))
print('exact orthogonality fixture and finite rational sweep passed')
for d in range(1,40):
 for i in range(d+1):
  for j in range(d+1):
   c,e=F(i,d),F(j,d)
   u,v=(1+c)/2,(1+e)/2
   good=u*(1-v)>=c/2
   assert good==((1+c)*(1+e)<=2)
   if good:
    w=[c/2,c/2,0,0]
    a=[u*v,u*(1-v),(1-u)*v,(1-u)*(1-v)]
    assert all(0<=x<=y for x,y in zip(w,a))
    assert w[0]+w[2]==w[1]+w[3]
    z=[y-x for x,y in zip(w,a)]
    assert z[0]+z[1]==z[2]+z[3]
print('exact unequal orthogonality-threshold rational sweep passed')
