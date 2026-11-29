from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb,log2
def cover(e):
    a,b,c=e
    return a+b+c-max(x+min(c,min(a-x,5)+min(b-x,5)) for x in range(min(a,b,5)+1))
def p(e):
    return F(comb(40-e,7),comb(40,7))
a=[]
b=[]
for e in combinations_with_replacement(range(36),3):
    if cover(e)>63:continue
    x,y,z=map(p,e)
    A=(x*y+x*z+y*z)/6
    if A: a.append((A,e))
    else:
        assert e[1:]==(34,34) and e[0]<=10
        b.append(e)
A,e=min(a)
B=F(1,12*comb(35,6)**2)
q=B/(A+B)
lam=q*A
print("A min",A,e,len(a), "critical",len(b))
print("B min",B,"prior A",q,"new certified",lam,"new bits",log2(38/lam),"gain",56.77203187278987-log2(38/lam))
