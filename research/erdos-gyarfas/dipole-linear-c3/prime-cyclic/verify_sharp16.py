
def has(L):
    start=(0,0,0)
    T=((0,0),(1,0),(0,1))
    seen={start}
    def step(s,k):
        u,x,y=s;a,b=T[k];e=1-2*u
        return 1-u,(x+e*a)%7,(y+e*b)%7
    def search(s,n):
        if n==1:return any(step(s,k)==start for k in range(3))
        for k in range(3):
            v=step(s,k)
            if v in seen:continue
            seen.add(v)
            if search(v,n-1):return True
            seen.remove(v)
        return False
    return search(start,L)
assert not has(4) and not has(8) and has(16)
print('connected 98-vertex abelian dipole cover: least dyadic length 16')


from math import isqrt
def check(p,q,w,a,b,n):
    start=(0,0,0,0);seen={start}
    powers=[pow(w,i,p) for i in range(q)]
    labels=[(0,0,0),(1,0,1),(a,1,b)]
    def step(st,k):
        side,e,x,y=st
        d=1-2*side;A,B,c=labels[k];t=(e+d*c)%q
        return 1-side,t,(x+d*A)%p,(y+d*powers[e if side==0 else t]*B)%p
    def walk(st,j):
        if j==1:return any(step(st,k)==start for k in range(3))
        for k in range(3):
            v=step(st,k)
            if v in seen:continue
            seen.add(v)
            if walk(v,j-1):return True
            seen.remove(v)
        return False
    return walk(start,n)
for q,p,w,a,b in ((2,5,4,1,1),(5,11,3,1,0)):
    assert all(p%d for d in range(2,isqrt(p)+1)) and pow(w,q,p)==1 and w!=1
    assert not check(p,q,w,a,b,4) and not check(p,q,w,a,b,8) and check(p,q,w,a,b,16)
    print('connected nonabelian sharp example, quotient',q,'order',2*q*p*p)
