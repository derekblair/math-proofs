from collections import Counter
def H(a):
    return [sum(t*(-1)**((x&y).bit_count()%2) for x,t in enumerate(a)) for y in range(len(a))]
surv=[]
for e in range(2,8):
    for extra in (-1,1):
        v=[0]*128
        for x in (0,1,2,4,8,16,32,64):v[x]=1
        v[(1<<e)-1]=extra
        a=[(-t+1)%3-1 for t in H(v)]
        w=sum(t!=0 for t in a)
        if w%2==0:continue
        xor=0
        for x,t in enumerate(a):
            if t:xor^=x
        A=H(a);b={0,1}
        for y,z in enumerate(A):
            b&={ (n+((y&xor).bit_count()%2))%2 for n in range(10)
                 if abs(2*z-6*(9-2*n)) in {4,12,20,36}}
        if b:surv.append((e,extra,w,min(A)))
assert surv==[(2,1,87,-45),(3,1,87,-45),(4,1,81,-39),(5,1,81,-39)]
print(surv)
