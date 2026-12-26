from functools import lru_cache
D=4096
T=6963  # 1.699951171875
@lru_cache(maxsize=None)
def mm(x0,y0,z0):
    x,y,z=sorted((x0,y0,z0),reverse=True)
    if z*(x+y)<=x*y:return x+y
    d=4*x*y*z; k=(x*y+y*z+z*x)**2
    return (k+d-1)//d

def bound(L,H):
    a,b,d=L; A,B,Q=H
    return min(2*D-b,D+3*B,D+Q+A,mm(D-a,D-d,D-b),
               max(D+3*A,D+B,mm(2*(D-d),D-b,2*(D-d))))
Q=[((0,0,0),(D,D,D))]; seen=0
while Q:
    l,h=Q.pop()
    L=list(l); H=list(h)
    H[0]=min(H[0],H[1]); L[1]=max(L[0],L[1])
    if any(a>b for a,b in zip(L,H)):continue
    seen+=1
    if bound(L,H)<=T:continue
    i=max(range(3),key=lambda q:H[q]-L[q]); t=(H[i]+L[i])//2
    assert L[i]<t<H[i], (L,H,bound(L,H))
    H1=H.copy(); L2=L.copy(); H1[i]=L2[i]=t
    Q.append((L,H1));Q.append((L2,H))
print('K2,4 exact weighted profile certificate',T,D,seen)
