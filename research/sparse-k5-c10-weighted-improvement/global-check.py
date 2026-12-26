from fractions import Fraction as F
def W(*shape):
 x,y,z=sorted(map(F,shape),reverse=True)
 if z*(x+y)<=x*y:return x+y
 return (x*y+x*z+y*z)**2/(4*x*y*z)
L,A,T,U,Z=map(F,('.47123143','.47316562','.46671538','.44998204','2.001367'))
B=1-L
charges={
'low root':1+F(17,8)*L,
'high singleton':W(1,1,1-A),
'central all weak':B+W(A+T,A,A),
'central owner all outside high':B-T+W(2*A,2*(2*A-U),2*A-U),
'central owner first outside low':B-T+min(B,2*A-U)+W(A+U,A,U),
'central preprocessing':max(1+A,B-T+2*A)
}
for k,x in charges.items():print(k,x,f'{float(x):.11f}')
r=(1+F(17*33,400)-Z)*F(400,17)
assert r>0 and r*r>89
assert max(charges.values())==charges['high singleton']<Z
# Shape dispatch monotonic bound for the central low-outside anchor.
values=[min(B,2*A-u)+W(A+u,A,u) for u in [U*i/4096 for i in range(4097)]]
assert values==sorted(values)
print('GLOBAL EXACT EXPONENT STRICTLY IMPROVES NAMED TWO-PLAN UPPER')
