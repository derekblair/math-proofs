import re,sys
from collections import Counter
from itertools import combinations,product
PAL={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()%2)
def H(a):return [sum(t*chi(x,y) for x,t in enumerate(a)) for y in range(len(a))]
def rank(q):
    for i in range(7):
        for x in range(128):
            if x>>i&1:q[x]^=q[x^(1<<i)]
    if any(t and x.bit_count()>2 for x,t in enumerate(q)):return -1
    b={}
    for i in range(7):
        v=sum(q[(1<<j)^(1<<i)]<<j for j in range(7) if j!=i)
        while v:
            x=v.bit_length()-1
            if x in b:v^=b[x]
            else:b[x]=v;break
    return len(b)
S=set()
for r in range(5):
    for m in range(r+1,min(6,1<<r)+1):
        basis=[0]+[1<<j for j in range(r)]
        for E in combinations([x for x in range(1<<r) if x not in basis],m-len(basis)):
            for sg in product((1,-1),repeat=len(E)):
                v=[0]*(1<<r)
                for x in basis:v[x]=1
                for x,f in zip(E,sg):v[x]=f
                a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
                A=[(128>>r)*t for t in H(a)]
                if max(map(abs,A))<=48 and sum(abs(t)>24 for t in A)<=2:
                    S.add((r,m,(128>>r)*sum(t!=0 for t in a)))
assert S=={(3,6,48),(4,6,72)}
assert len(sys.argv)==5
p=Counter();c=Counter()
for line in open(sys.argv[1]):
    z={k:int(v) for k,v in re.findall(r'(\w+)=([0-9]+)',line)}
    k,w=z['k'],z['w'];c[k,w]+=1;p[k,w]+=z['pins']
assert sum(c.values())==70262
assert {w for k,w in c if k==0}=={80,92}
for k,w in [(1,59),(0,56),(1,95),(0,68),(2,56),(1,53),(0,50)]:
    assert not c[k,w]
for k,w in [(2,62),(2,74)]:assert not p[k,w]
assert all(w>50 for k,w in c if k<=2)
C=Counter()
for size,name in [(13,sys.argv[2]),(15,sys.argv[3])]:
    e=size-8
    for line in open(name):
        x=list(map(int,line.split()))
        if x[-1]!=0:continue
        v=[0]*128
        for j in [0]+[1<<j for j in range(7)]:v[j]=1
        for j,t in zip(x[:e],x[e:2*e]):v[j]=t
        a=[(-t+1)%3-1 for t in H(v)]
        w=sum(t!=0 for t in a)
        if size==13 and w!=92:continue
        if size==15:
            A=H(a)
            assert all(t*2 in PAL or -t*2 in PAL for t in A)
            C[15,w,rank([int(2*t not in PAL) for t in A])]+=1
        else:
            Z=[j for j,t in enumerate(a) if not t]
            d=max(abs(sum(chi(j,y) for j in Z)) for y in range(1,128))
            C[13,w,(len(Z)+d)//2]+=1
assert C=={(15,66,4):510,(13,92,24):56}
assert not open(sys.argv[4]).read().strip()
print(S,C)
