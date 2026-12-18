from fractions import Fraction as F
B=2**22
A=1150**3
assert A==1520875000
assert 3*F(3,250)<F(19,100)**2
assert 3-2*F(19,100)>F(23,10)+F(1,100)
assert F(2)+F(1,4)+F(3,1000)+F(1,100)<F(23,10)
raw=F(19,100)*F(49,50)*F(79,100)/2
mark=F(67,25)*F(3,250)**2
old1=F(7,128)+F(28,B)
old2=F(231,3200)+F(53,200000)
assert max(raw+mark,old1,old2)+F(2,B*B)+F(1,B**3)<F(37,500)
r=F(3,250)
D=r*(F(4,9)-F(20,9)*r+F(325,108)*r*r)
assert D>F(1,200)
delta=F(1,200)-6*F(122,125)**2/1150
assert delta>0
rows=[(delta,10,1,3),(F(2,27)-F(5,72),0,3,5),
      (F(2,27)-F(37,500),0,1,3),(F(2,27)-F(281,4000),F(7,8),5,6)]
print("new low raw, mark; middle deficit, saving:",raw,mark,D,delta)
for h,q,l,c in rows:
    gap=h*A-q-F(l,A)-F(c,A*A)
    assert gap>1
    print("margin/a^2",gap)
assert A*A-2>A+1
print("refined cutoff controls PASS",A)
