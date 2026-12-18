from itertools import combinations, product

P={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()&1)
def canon(x,y,s,t):
    q=(x.bit_count(),y.bit_count(),(x&y).bit_count(),s,t)
    return min(q,(q[1],q[0],q[2],t,s))
D={}
for x,y in combinations([i for i in range(64) if i.bit_count()>=2],2):
    for s,t in product((1,-1),repeat=2):
        D.setdefault(canon(x,y,s,t),(x,y,s,t))
H=[[chi(x,y) for x in range(64)] for y in range(64)]
for x,y,s,t in D.values():
    a=[(7-2*i.bit_count()+s*H[x][i]+t*H[y][i]+130)%3-1 for i in range(64)]
    A=[2*sum(u*v for u,v in zip(a,h)) for h in H]
    w=2*sum(t!=0 for t in a)
    for k in (6,8,10,12):
        if all(any((u:=2*t-6*(k-2*n)) in P or -u in P for n in range((k//2)%2,k+1,2)) for t in A):
            for occ in range(1+min(2,12-k)):
                print(k,occ,w,x,y,s,t,"half",0,0)
        if any(t%4 for t in A):continue
        h=(k-2)//2
        flag=lambda t,b:any((-1)**(1+h//2+n//2+b)*(2*t-6*(k-2*n)) in P for n in range(h%2,k+1,2))
        if not flag(0,0):continue
        v=[(flag(t,0),flag(t,1)) for t in A]
        if any(not any(row) for row in v):continue
        for b in (0,1):
            for u in range(64):
                if all(p[b^((u&i).bit_count()&1)] for i,p in enumerate(v)):
                    for occ in range(1+min(2,12-k)):
                        print(k,occ,w,x,y,s,t,"zero",b,u)
