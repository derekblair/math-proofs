from itertools import product
T={4,8,16,32}
allowed={j:{d for d in range(1,j+1) if j+d not in T and 15+j-d not in T} for j in range(2,8)}
assert allowed=={2:set(),3:{3},4:{1,2},5:{1,2,5},6:{1,3,4,6},7:{2,3,4,5,7}}
expected={(5,3,3):[],(4,3,4):[(-3,-1)],(3,3,5):[],(3,4,4):[(-2,-1),(-1,-2)],(2,3,6):[(-3,1)],(2,4,5):[(-1,-1)]}
actual={}
for a,b in product(range(3,7),repeat=2):
 m=11-a-b
 if a>b or m<2:continue
 sol=sorted((s*x,t*y) for x,y,s,t in product(allowed[a],allowed[b],(-1,1),(-1,1)) if m+s*x+t*y==0)
 actual[m,a,b]=sol
 print(m,a,b,sol)
assert actual==expected
assert [(m,a,b,U) for (m,a,b),sol in actual.items() for U in sol if -1 not in U]==[(2,3,6,(-3,1))]
