from itertools import combinations,product
PAL={12,-4,-20,-36}
def H(a):return [sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(a)) for y in range(len(a))]
spike=(1,2,64)
flat=(2,4,32)
basis3=(3,4,80)
basis4=(4,5,88)
for k,smax,cap,expected in [(18,5,4,{flat,basis3,basis4}),
                             (20,5,6,{spike,flat,basis3,basis4}),
                             (22,4,8,{spike,flat,basis3})]:
    # At a zero of A, |T| is 2 or 6. The only viable parity
    # makes T=2 mod 4, and the palette fixes the phase.
    n2=(k-2)//2
    phase=lambda n:(-1)**(1+n2//2+n//2)
    d={}
    for n in range(n2%2,k+1,2):
        t=k-2*n;d[abs(t)]=phase(n)*t
    assert d=={j:(-1 if j%8==2 else 1)*j for j in range(2,k+1,4)}
    zero=sorted(t for t in range(-k,k+1,2) if 6*t in PAL or -6*t in PAL)
    assert zero==[-6,-2,2,6]
    assert all(-6*t*phase((k-t)//2) in PAL for t in zero)
    assert max(abs(3*i+b//2) for i in d.values() for b in PAL)==72
    surv=set()
    for r in range(smax):
        for m in range(r+1,min(smax,1<<r)+1):
            S=[0]+[1<<j for j in range(r)]
            for E in combinations([x for x in range(1<<r) if x not in S],m-len(S)):
                for sgn in product((1,-1),repeat=len(E)):
                    v=[0]*(1<<r)
                    for x in S:v[x]=1
                    for x,f in zip(E,sgn):v[x]=f
                    a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
                    A=[(128>>r)*x for x in H(a)]
                    hi=sum(abs(x)>48 for x in A);mid=sum(24<abs(x)<=48 for x in A)
                    if max(map(abs,A))>72 or 3*hi+mid>cap:continue
                    surv.add((r,m,(128>>r)*sum(t!=0 for t in a)))
    assert surv==expected
    print(k,sorted(surv))
