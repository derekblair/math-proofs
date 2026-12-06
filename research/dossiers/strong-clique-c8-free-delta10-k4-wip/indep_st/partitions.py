from math import comb
U={n:comb(n,2) for n in range(1,7)}; U.update({7:17,8:20,9:23,10:26,11:30,12:33,13:36,14:42,15:48})
# note U(14)=42,U(15)=48 from LADDER3 (U2(14)=39 would be tighter but needs CH(14)); use both
U2={**U,14:39,15:None}
def parts(t,mx=None):
    if t==0: yield []; return
    for k in range(min(t,mx or t),0,-1):
        for r in parts(t-k,k): yield [k]+r
for (u,t,need) in [(0,7,50),(1,6,40),(2,5,30)]:
    res=[]
    for p in parts(t):
        e=sum(U[2*k+1] for k in p)   # odd size gives more edges (monotone U)
        res.append((e,p))
    res.sort(reverse=True)
    print((u,t),'need',need,'max-first:',res[:4])
