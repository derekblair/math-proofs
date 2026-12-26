from itertools import combinations_with_replacement,product
from subprocess import run,PIPE
from collections import defaultdict,Counter
import sys

budget,target,cap=map(int,sys.argv[1:4])
ops=sys.argv[4:]
assert len(ops)==4
Y=tuple(map(int,sys.stdin.readline().split()))
assert len(Y)==64
def call(i,*args,inp=''):
    return run([ops[i],*map(str,args)],input=inp,text=True,stdout=PIPE,stderr=PIPE,check=True).stdout
def data(R):
    return ''.join(' '.join(map(str,Y))+'\n' for Y in R)
def collapse(R):
    return [tuple(map(int,l.split())) for l in call(0,inp=data(R)).splitlines()]
def raw(j):
    return {12:-8,14:4,16:-2}.get(j,j)
assert all(y not in (12,14,16) for y in Y)
O={i for i,y in enumerate(Y) if (y+8)%3}
b=budget
H0=[{x for x in range(64) if (x&d).bit_count()%2==p}
    for d,p in product(range(1,64),range(2))]
H0=[S for S in H0 if all(Y[x] in (-8,4) for x in S)]
X={i for i,v in enumerate(Y) if v in (-8,4,-2)}
frames=[]
for a in range(1,64):
    for c in range(a+1,64):
        if c>=(a^c):continue
        H=[0,a,c,a^c]
        for j in range(1,64):
            if j not in H:H.extend(x^j for x in H[:])
        root=tuple(Y[x] for x in H)
        first=sum(any(x in O for x in H[i:i+4]) for i in range(0,64,4))
        mask=sum(1<<i for i in range(16) if all(x not in O for x in H[4*i:4*i+4]))
        frames.append((H,root,first,mask))
A=[Y];final=[]
for e in range(0,cap+1):
    if e:
        C=set()
        for row in A:
            for j,v in enumerate(row):
                if v not in (-8,4,-2):continue
                W=list(row);W[j]={-8:12,4:14,-2:16}[v];C.add(tuple(W))
        A=collapse(sorted(C))
    valid=[]
    for row in A:
        assert tuple(map(raw,row))==Y
        T={j for j,u in enumerate(row) if u!=Y[j]}
        assert len(T)==e and T<=X
        if all((c:=len(S&T))>=2 and c%2==0 for S in H0):valid.append(T)
    final.extend(valid)
    print('valid level',e,len(A),len(valid),flush=True)
types=sorted(set(Y))
loc={y:[i for i,v in enumerate(Y) if v==y] for y in types}
identifiers={}
bank=defaultdict(set)
for ix,T in enumerate(final):
    H,Z,s,marker,tag=min(
        ((H,Z,f,mask,
          sum(1<<j for j,x in enumerate(H) if x in T))
         for H,Z,f,mask in frames),
        key=lambda p:(p[2]+sum(bool(p[4]>>(4*i)&15) for i in range(16) if p[3]>>i&1),
                      p[2],p[1],p[4]))
    for L in call(2,b,-3,cap,inp=data([Z])+f'{tag}\n').splitlines():
        if not L:continue
        assert len(L)==64
        S=[0]*64
        for j,ch in enumerate(L):S[H[j]]=int(ch,16)
        assert {i for i in X if S[i]%3}==T
        weight=sum(x*x for x in S)
        assert weight%128==0
        pure=sum(Y[x] in (-8,4) for x in T)
        met=tuple(tuple(sum(S[j]==k for j in loc[u]) for k in range(0,13,2))
                  for u in types)
        if met not in identifiers:identifiers[met]=len(identifiers)
        cls=(pure,len(T)-pure,identifiers[met],weight//64)
        bank[cls].add(''.join(format(x,'x') for x in S))
    if ix%100==99:print('tag orbits processed',ix+1,flush=True)

M=defaultdict(set)
for L in product((-14,-6,2,10),repeat=4):
    y=sum(L)//4
    if y not in types:continue
    V=[abs(sum(t*(-1)**((a&i).bit_count()%2) for i,t in enumerate(L)))//4 for a in (1,2,3)]
    cost=L.count(-6)+L.count(2)-int((y+8)%3!=0)
    M[y].add((cost,tuple(V.count(j) for j in range(0,13,2))))
C={}
for y in types:
    D={(0,)*7:1}
    for _ in loc[y]:
        F={}
        for row,mask in D.items():
            for cost,u in M[y]:
                t=tuple(a+c for a,c in zip(row,u))
                F[t]=F.get(t,0)|((mask<<cost)&((2<<b)-1))
        D={h:m for h,m in F.items() if m}
    C[y]=D
Q=list(identifiers)
B=defaultdict(list)
for x in sorted(bank):B[x[3]].append(x)
R=[]
for a,c in combinations_with_replacement(sorted(bank),2):
    for d in B[target-a[3]-c[3]]:
        if c>d or a[0]+a[1]+c[0]+c[1]+d[0]+d[1]>b:continue
        q=1
        for j,y in enumerate(types):
            z=tuple(u+v+w for u,v,w in zip(Q[a[2]][j],Q[c[2]][j],Q[d[2]][j]))
            mask=C[y].get(z,0);h=0
            while mask:
                e=mask&-mask;mask^=e
                h|=q<<(e.bit_length()-1)
            q=h&((2<<b)-1)
            if not q:break
        if (q>>b)&1:R.append((a,c,d))
print('mixed scalar profiles',len(bank),'triples',len(R),flush=True)
if R:
    G=call(1,inp=data([Y])).splitlines()
    want=sorted({x for L in R for x in L})
    print('group',G[0],'class sizes', {v:len(bank[v]) for v in want},flush=True)
    inp=data([Y])+f'{b}\n'+'\n'.join(G)+f'\n{len(want)}\n'
    for v in want:inp+=data([(*v,len(bank[v]))])+'\n'.join(sorted(bank[v]))+'\n'
    inp+=f'{len(R)}\n'+data((*a,*c,*d) for a,c,d in R)
    z=call(3,inp=inp)
    print(z,end='',flush=True)
    assert all(x.endswith('survivors 0') for x in z.splitlines())
