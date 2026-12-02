"""The minimal (with respect to number of collisions) signed theta."""
from collections import deque
u,v=0,1
P=(u,)+tuple(range(2,15))+(v,)
Q=(u,)+tuple(range(15,30))+(v,)
assert (len(P)-1,len(Q)-1)==(14,16)
A={x:{} for x in range(30)}
def edge(a,b,p):
    assert b not in A[a] and a!=b
    A[a][b]=A[b][a]=p
edge(u,v,1)
for C in (P,Q):
    for a,b in zip(C,C[1:]):edge(a,b,0)
R={x:tuple(A[x]) for x in A}
R[u]=(v,P[1],Q[1]);R[v]=(u,Q[-2],P[-2])
def lift(x,s,y):return 2*y+(s^A[x][y])
rot={}
for x in A:
    for s in range(2):
        rot[2*x+s]=tuple(lift(x,s,y) for y in (R[x] if s==0 else reversed(R[x])))
darts={(x,y) for x in rot for y in rot[x]}
faceof={}
lens=[]
while darts:
    a,b=min(darts);count=0
    while (a,b) in darts:
        darts.remove((a,b));faceof[a,b]=len(lens)
        C=rot[b];a,b=b,C[(C.index(a)+1)%len(C)]
        count+=1
    lens.append(count)
assert sorted(lens)==[30,30,32,32]
assert len(rot)-sum(map(len,rot.values()))//2+len(lens)==2
for a,b in faceof:assert faceof[a,b]!=faceof[b^1,a^1]
def antis(x):
    d={x:0};q=deque([x])
    while q:
        y=q.popleft()
        if y==x^1:return d[y]
        for z in rot[y]:
            if z not in d:d[z]=d[y]+1;q.append(z)
W=[antis(x) for x in rot]
assert min(W)==15
assert all(w>=15 for w in W)
# Follow R,P reverse,R,Q reverse. Each long path stays in its sheet.
d=(2*u,)+tuple(2*x+1 for x in P[::-1])+tuple(2*x for x in Q[::-1][:-1])
assert len(d)==len(set(d))==32
assert all(b in rot[a] for a,b in zip(d,d[1:]+d[:1]))
A=sum(len(R[x]) for x in R)//2
print('theta: base V=30 E='+str(A)+', lift faces',sorted(lens),'shortest signed walk',min(W))
print('theta base cycle lengths [15,17,30]; lift simple 32; only two paired vertices in D')
