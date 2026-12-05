def H(a):
    a=a[:]
    d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
surv=[]
for e in range(2,8):
    for extra in (-1,1):
        v=[0]*128
        for x in (0,1,2,4,8,16,32,64):v[x]=1
        v[(1<<e)-1]=extra
        a=[(-t+1)%3-1 for t in H(v)]
        w=sum(t!=0 for t in a);xor=0
        for x,t in enumerate(a):
            if t:xor^=x
        A=H(a)
        for k in range(10):
            if (k-w)%2:continue
            b={0,1}
            for y,z in enumerate(A):
                b&={ (n+((y&xor).bit_count()%2))%2 for n in range(k+1)
                     if abs(2*z-6*(k-2*n)) in {4,12,20,36}}
            if b:surv.append((e,extra,k,w,max(map(abs,A))))
assert surv==[(2,-1,6,84,36),(2,-1,8,84,36),(2,1,9,87,45),
              (3,-1,6,84,36),(3,-1,8,84,36),(3,1,9,87,45),
              (4,-1,8,90,42),(4,1,7,81,39),(4,1,9,81,39),
              (5,-1,8,90,42),(5,1,7,81,39),(5,1,9,81,39)]
print(surv)
