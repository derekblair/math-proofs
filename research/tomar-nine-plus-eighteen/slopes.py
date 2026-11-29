def add(x,y):return ((x%3+y%3)%3)+3*((x//3+y//3)%3)
def mul(x,y):
 a,b=x%3,x//3;c,d=y%3,y//3
 return ((a*c+2*b*d)%3)+3*((a*d+b*c)%3)
def div(x,y):return mul(x,next(z for z in range(1,9)if mul(y,z)==1))
if __name__=="__main__":
 for a in range(1,9):
  for b in range(1,a):
   if a==2 or b==2:continue
   r=div(a,b);s=div(add(1,a),add(1,b)); O=[1]
   for z in O:
    for j in (mul(r,z),mul(s,z)):
     if j not in O:O.append(j)
   if len(O)<8:print(a,b,r,s,sorted(O))
