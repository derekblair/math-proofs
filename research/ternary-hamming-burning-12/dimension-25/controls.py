from math import comb

n=25
holes=[]
for a in range(9):
 for b in range(10):
  c=n-a-b
  if 0<=c<=10:holes.append(((a,b,c),comb(n,a)*comb(n-a,b)))
assert len(holes)==6
U=sum(x for _,x in holes)
balls=[1]*14
for _ in range(n):
 balls=[balls[0]]+[a+2*b for a,b in zip(balls[1:],balls)]
T=sum(balls)
assert T==sum((14-j)*comb(n,j)*2**j for j in range(14))==133407062264
assert U==134386895500 and U-T==979833236
for p,w in holes:print(p,w)
print('uncovered',U,'tail',T,'margin',U-T,'PASS')
