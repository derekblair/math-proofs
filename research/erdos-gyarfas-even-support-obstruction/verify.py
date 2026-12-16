from collections import deque
from math import gcd
from functools import reduce
# Literal small deck for exact C4/C8 check; general theorem uses a
# finite free-group quotient rather than restricting to cyclic decks.
T=19;s=1024
v=[41,589,628,611,654,363,767,225,405,355,708,844,466,659,185,249,990,434,260]
assert len(v)==T and reduce(gcd,[s]+v)==1
# Independent base closed-walk census through length eight.
prof=set()
def words(u,d,word):
    if d and u==0 and d[-1]!=-d[0]:
        coeff=[0]*T
        for i,e in word:coeff[i%T]+=e
        prof.add(tuple(coeff))
    if len(d)==8:return
    for k in (-2,-1,1,2):
        if d and d[-1]==-k:continue
        words(u+k,d+[k],word+([(min(u,u+k),1 if k>0 else -1)] if abs(k)==2 else []))
words(0,[],[])
Q={W[d:]+W[:d] for W in prof for d in range(T)}
assert len(Q)==1330 and all(sum(a*b for a,b in zip(W,v))%s for W in Q)
print('Literal deck: 1330 bounded base voltage profiles, no short neutral profile')
# Complete actual high/cubic quotient and lift.
A=[set()for _ in range(T)];out=[[]for _ in range(T)]
arr=[[]for _ in range(T)]
E=[]
def new():
    A.append(set());return len(A)-1
def add(a,b,c):
    c%=s;A[a].add((b,c));A[b].add((a,-c%s))
for i in range(T):
    for d in (1,2):
        k=(i+d)%T;gain=v[i] if d==2 else 0
        x=new();out[i].append(x);add(i,x,0)
        if i+d>=T:
            y=new();add(x,y,0);add(y,k,gain);arr[k].append((y,gain))
        else:
            add(x,k,gain);E.append((i,k,gain))
for x,y in out:add(x,y,0)
assert list(map(len,arr))[:2]==[2,1] and all(not x for x in arr[2:])
(x,a),(y,b)=arr[0];add(x,y,a-b)
(x,_),=arr[1];add(x,x,s//2)
assert len(A)==3*T+3
assert all(len(row)==(4 if i<T else 3) for i,row in enumerate(A))
def IDs(row,z):return [s*y+(z+c)%s for y,c in A[row]]
# Deck translations are exact automorphisms; all orbit representatives
# (type,0) are checked against unrestricted simple-cycle search.
for K in (4,8):
    for t in range(len(A)):
        r=t*s
        def dfs(x,k,X):
            if k==K-1:return r in IDs(*divmod(x,s))
            return any(y not in X and dfs(y,k+1,X|{y})for y in IDs(*divmod(x,s)))
        assert not dfs(r,0,{r}),(t,K)
print('Actual literal high/cubic graph: 19,456 degree-four highs, 41,984 cubic sites, no C4/C8')
# Deletion-minimality replay on every deck-orbit representative.
G=[IDs(i,z)for i in range(len(A)) for z in range(s)]
deg=[len(row)for row in G]
for t in range(len(A)):
    D=deg[:];D[t*s]=0;Q=deque([t*s]);k=0
    while Q:
        x=Q.popleft();k+=1
        for y in G[x]:
            if D[y]>=3:
                D[y]-=1
                if D[y]<3:Q.append(y)
    assert k==len(G)
print('Every single-site deletion removes the whole 61,440-vertex 3-core')
# Literal unrolled M order and exact incidence rank by sparse row reduction.
H=[[]for _ in range(T*s)]
for i,j,c in E:
    for z in range(s):
        a=i*s+z;b=j*s+(z+c)%s;H[a].append(b);H[b].append(a)
width=peak=0
for u,row in enumerate(H):
    width+=sum(y>u for y in row)-sum(y<u for y in row);peak=max(peak,width)
assert width==0 and peak==3*s
assert sum(4-len(L) for L in H)==6*s
cols={u:u-2*s for u in range(2*s,(T-2)*s)}
p={}
for row in H:
    x=sum(1<<cols[y] for y in row if y in cols)
    while x:
        j=(x&-x).bit_length()-1
        if j not in p:p[j]=x;break
        x^=p[j]
assert len(p)==len(cols)
print('Unrolled auxiliary: clean interior column rank',len(p),'order width',peak,'private deficit',6*s)
