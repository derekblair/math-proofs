from itertools import combinations
from windows import supports
D={4,8,16,32}
A,B=supports(0)
assert (A,B)==supports(1)
port={(0,1):A[0,1],(0,2):A[0,2],(1,2):A[1,2]}
assert port=={(0,1):{1,5,11,16},(0,2):{2,4,10,15},(1,2):{1,5,11,16}}
def cases(n):
 if n not in D:
  for i,j in combinations(range(1,n),2):
   P=((0,i,j))
   if all(t+s+2 not in D for (x,y),W in port.items() for t in (P[y]-P[x],n+P[x]-P[y]) for s in W):
    yield n,i,j-i,n-j
if __name__=='__main__':
 for n in range(3,26):
  for R in cases(n):print(*R)
