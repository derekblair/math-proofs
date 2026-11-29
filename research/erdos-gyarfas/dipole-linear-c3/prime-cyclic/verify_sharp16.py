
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
