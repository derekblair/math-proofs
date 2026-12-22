"""Independent exact compatibility clique graph at the original base KTS."""
from itertools import combinations,product
from signature import Fixed,read
from search import GOOD,chart,solve_new

def pairs(xs):
    return sum(1<<(117*a+b)for c in xs for a,b in combinations(sorted(c),2))

W,T,A,B=read('THREE-WITNESS.json')
F=Fixed(T,[])
possible=[]
for m in combinations(range(13),4):
    C,Y=solve_new(F,B,set(m))
    if C:print('native',m,'candidate classes',len(C),'covers',len(Y),flush=True)
    if Y:possible.append((set(m),[(R,pairs(R)) for R in Y]))
G={}
for i,j in combinations(range(len(possible)),2):
    P,X=possible[i];Q,Y=possible[j]
    if len(P&Q)!=1:continue
    M=[{b for b,(RY,f)in enumerate(Y)if not(e&f)}for RX,e in X]
    G[i,j]=M
    print('native pair',i,j,sum(map(len,M)),flush=True)
trip=0;quad=0; ts=[]
for i,j,k in combinations(range(len(possible)),3):
    ni=0
    if not all(p in G for p in [(i,j),(i,k),(j,k)]):continue
    for a,item in enumerate(possible[i][1]):
        for b in G[i,j][a]:
            for c in G[i,k][a]&G[j,k][b]:
                ni+=1
                for l in range(k+1,len(possible)):
                    if not all((p,l) in G for p in (i,j,k)):continue
                    if chart([possible[x][0]for x in (i,j,k,l)]) not in GOOD:continue
                    Q=G[i,l][a]&G[j,l][b]&G[k,l][c]
                    if Q:print('native FOUR',i,j,k,l,a,b,c,min(Q),flush=True)
                    quad+=len(Q)
    if ni:ts.append((i,j,k,ni))
    trip+=ni
print('native triple counts',ts,'total',trip,'quadruples',quad)
