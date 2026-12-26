from itertools import combinations, product

P={12,-4,-20,-36}
def ch(x,y):
    return 1-2*((x&y).bit_count()%2)
def canon(x,y,s,t):
    k=(x.bit_count(),y.bit_count(),(x&y).bit_count(),s,t)
    return min(k,(k[1],k[0],k[2],t,s))

D={}
for x,y in combinations([i for i in range(32) if i.bit_count()>=2],2):
    for s,t in product((1,-1),repeat=2):
        a=[(-(6-2*i.bit_count()+s*ch(i,x)+t*ch(i,y))+130)%3-1 for i in range(32)]
        w=4*sum(z!=0 for z in a)
        B=[sum(z*ch(i,j) for i,z in enumerate(a)) for j in range(32)]
        for k in (10,12,14):
            h=(k-2)//2
            if not all(any((-1)**(h//2+n//2)*(8*b-6*(k-2*n)) in P for n in range(h%2,k+1,2)) for b in B):
                continue
            assert w in (52,76,100)
            D.setdefault((k,w,canon(x,y,s,t)),(x,y,s,t))
for (k,w,_),(x,y,s,t) in sorted(D.items()):
    cap={(10,76):2,(10,100):2,(12,100):0}.get((k,w),-1)
    for p in range(cap,cap+1) if cap>=0 else ():
        print(k,p,w,x,y,s,t)
