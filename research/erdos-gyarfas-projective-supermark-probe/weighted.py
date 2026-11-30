from itertools import product
P=(4,8,16,32)
def forbidden(l,k):
    assert 0<=k<=l,(l,k)
    return any(l+k<=b<=l+2*k for b in P)
def checked(d,x,types,y, trace=False):
    assert len(x)==len(y)==len(types)==d
    k=sum(x)
    rimD=[a for a,b in types]
    rimK=[b for a,b in types]
    A=[x[i]+x[(i+1)%d] for i in range(d)]
    B=[x[(i+1)%d]+y[i] for i in range(d)]
    if forbidden(d,k) or any(forbidden(a,b) for a,b in types):return False
    if (d+k==5 and any(a+b==5 for a,b in types)) or any(sum(types[i])==sum(types[(i+1)%d])==5 for i in range(d)):return False
    for i,(a,b) in enumerate(types):
        prev,cur=y[i-1],y[i]
        if a==3:
            if prev!=cur or b!=A[i]+cur:return False
        else:
            if not A[i]+prev+cur<=b<=A[i]+prev+cur+a-4:return False
    for i in range(d):
        ll=kk=0
        for s in range(d-1):
            j=(i+s)%d
            ll+=rimD[j];kk+=rimK[j]
            if s:ll-=2;kk-=B[j-1]
            if forbidden(ll,kk):return False
    for mask in range(1<<d):
        ll,kk=d,k
        for i in range(d):
            if not (mask>>i&1):continue
            ll+=rimD[i]-2;kk+=rimK[i]-A[i]
            if mask>>((i+1)%d)&1:ll-=2;kk-=B[i]
        if forbidden(ll,kk):return False
    return True

def profile(d,k,types):
    for x in product((0,1),repeat=d):
        if sum(x)!=k:continue
        for y in product((0,1),repeat=d):
            if checked(d,x,types,y):return x,y
    return None

if __name__=='__main__':
    small=[(d,k) for d in range(3,15) for k in range(d+1) if not forbidden(d,k) and d+k>=5]
    for d,k in ((3,2),(4,1),(5,0),(5,1),(6,0),(6,3),(7,0)):
        if forbidden(d,k):continue
        print((d,k),[(t,profile(d,k,[t]*d)) for t in small if profile(d,k,[t]*d)],flush=True)
