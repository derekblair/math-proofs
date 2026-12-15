from itertools import product
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1; y>>=1
        if x&4:x^=7
    return z
P=[v for v in product(range(4),repeat=2) if any(v)]
A=[sum(1<<j for j,(u,v) in enumerate(P) if mul(x,v)^mul(y,u)==1) for x,y in P]
D=[4 if not x else next(j for j in range(4) if mul(x,j)==y) for x,y in P]
best={}
pop=1<<len(P)
Edges=[0]*pop
for mask in range(pop):
    b=mask.bit_count()
    if mask:
        bit=mask&-mask;rest=mask^bit
        Edges[mask]=Edges[rest]+(A[bit.bit_length()-1]&rest).bit_count()
    d=sorted([sum(1 for j,x in enumerate(D) if mask>>j&1 and x==p) for p in range(5)],reverse=True)
    gain=Edges[mask]
    for a in range(22-b):
        reach=sum(d[:a])
        for n in range(2):
            r=a+b+n
            s=gain+reach+n*a-b-n
            if r<=21 and s>best.get(r,(-99,0,0,0))[0]:
                best[r]=(s,mask,a,n)
for r in range(1,22):
    s,m,a,n=best[r]
    print(r,s,m,a,n,[P[i] for i in range(len(P)) if m>>i&1])
