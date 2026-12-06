from explore import *
B=(0,1,1,3)
E=[(0,(0,0)),(0,(0,1)),(1,(0,1)),(1,(1,1)),(1,(1,3)),(1,(0,3))]
for d in range(7,11):
 best={}; bad=[]
 for F in combinations_with_replacement(range(6),d):
  if not ok(F):continue
  for k in range(1,d//2+1):
   for e in combinations_with_replacement(range(len(E)),k):
    endpoint=[]
    plus=[]
    for i in e:
     typ,ports=E[i]
     endpoint.extend(2 if j==3 else j for j in ports)
     plus.append(diff(A if typ==0 else B,ports))
    if diff(F,endpoint) is None:continue
    if any(not ok(F+tuple(x for i,V in enumerate(plus) if mask>>i&1 for x in V)) for mask in range(1,1<<k)):continue
    a=sum(E[i][0]==0 for i in e); b=k-a
    best.setdefault((a,b),(F,e))
 assert max((2*a+b for a,b in best),default=0)=={7:4,8:4,9:6,10:6}[d]
 print(d, sorted(best), 'max hypothetical cost', max((2*a+b for a,b in best),default=0)/2)
 for (a,b),(F,e) in best.items():
    if a+b==max((u+v for u,v in best),default=0):print(' ',a,b,F,e)
