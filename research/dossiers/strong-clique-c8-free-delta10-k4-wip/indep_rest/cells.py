# naive cell bound B(u,t) = 10u + EX(t) ; EX from ex(n,C8) (own-verified n<=10) and deletion recursion bounds above
from math import comb
ex={n:comb(n,2) for n in range(1,8)}; ex.update({8:22,9:24,10:27})
def nxt(prev,n):
    e=0
    while True:
        e+=1
        if e-(2*e//n)>prev: return e-1
for n in range(11,16): ex[n]=nxt(ex[n-1],n)   # upper bounds only
print({n:ex[n] for n in range(8,16)})
def parts(t,mx=None):
    if t==0: yield []; return
    for k in range(min(t,mx or t),0,-1):
        for r in parts(t-k,k): yield [k]+r
EX={t:max(sum(ex[2*k+1] for k in p) for p in parts(t)) for t in range(0,8)}
print('EX',EX)
over=[]
for u in range(8):
    for t in range(0,8-u):
        B=10*u+EX[t]
        if B>49: over.append((u,t,B))
print('cells with naive bound >49:',[(u,t) for u,t,B in over])
