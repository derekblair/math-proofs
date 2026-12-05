import re,sys
from collections import Counter
assert len(sys.argv)==6
D={}
for e,name in zip((6,7),sys.argv[1:3]):
    c=Counter();q=Counter()
    for line in open(name):
        d={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)}
        k,w=d["k"],d["w"]
        c[k,w]+=1;q[k,w]+=d["pins"]
    assert sum(c.values())=={6:88281,7:2840}[e]
    D[e]=(c,q)
positive=lambda q:{k:n for k,n in q.items() if n}
assert positive(D[6][1])=={(0,76):504,(1,73):811,(2,76):67886}
assert positive(D[7][1])=={(0,96):543}
assert not D[7][0][0,48]
assert "minforms=318" in open(sys.argv[3]).read()
assert "minforms=186" in open(sys.argv[3]).read()
# The quotient program's only minimum-occupancy buckets are 19 and 20.
assert [int(x) for x in re.findall(r'cosets=(\d+) pairs=\d+ minforms=[1-9]\d*',open(sys.argv[3]).read())]==[19,20]
def H(a):
    a=a[:];d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
P={12,-4,-20,-36}
def rankq(q):
    for i in range(7):
        for x in range(128):
            if x>>i&1:q[x]^=q[x^(1<<i)]
    if any(t and x.bit_count()>2 for x,t in enumerate(q)):return -1
    b={}
    for i in range(7):
        v=sum(q[(1<<j)^(1<<i)]<<j for j in range(7) if i!=j)
        while v:
            j=v.bit_length()-1
            if j in b:v^=b[j]
            else:b[j]=v;break
    return len(b)
def arank(S):
    b={}
    for x in S:
        v=x^S[0]
        while v:
            j=v.bit_length()-1
            if j in b:v^=b[j]
            else:b[j]=v;break
    return len(b)
C=Counter()
for line in open(sys.argv[4]):
    p=list(map(int,line.split()))
    if p[-1]!=0:continue
    v=[0]*128
    for x in [0,1,2,4,8,16,32,64]:v[x]=1
    for x,s in zip(p[:7],p[7:14]):v[x]=s
    a=[(-z+1)%3-1 for z in H(v)]
    Z=[x for x,t in enumerate(a) if not t]
    if len(Z)!=32:continue
    A=H(a); assert all(2*z in P or -2*z in P for z in A)
    if rankq([int(2*z not in P) for z in A])==6:C[arank(Z)]+=1
assert C=={7:543}
# Independent oddness control for the rank-six, seven-site basis.
v=[0]*64
for x in (0,1,2,4,8,16,32):v[x]=1
B=H([(z+1)%3-1 for z in H(v)])
assert all(t%2 for t in B)
assert open(sys.argv[5]).read().count("('half', 6, 7, 86): 1")==3
print("Only opposite weight 96 survives at size fifteen; all 543 zero sets span rank seven.")
