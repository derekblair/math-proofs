from fractions import Fraction as F
epsilon=F(1,1000);t=F(1,6)-epsilon
best=(F(100),None)
for I in range(65):
 for J in range(65):
  if not I+J:continue
  hi=(I+1)*(J+1)-1
  # Function is monotone on both sides of sigma=1/t.
  for r in {1,min(hi,1//t),min(hi,1+1//t),hi}:
   candidate=t+t*(I+J)/r+max(F(0),t-F(1,r))
   best=min(best,(candidate,(I,J,r)))
print('lower envelope minimum over degrees <=64:',best)
assert best[0]==8*t/5>F(1,4)
