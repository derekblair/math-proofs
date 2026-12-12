from functools import lru_cache
from sys import argv
D=65536
T=int(argv[1]) if len(argv)>1 else 118080
@lru_cache(maxsize=None)
def W(x,y,z):
    a,b,c=sorted((x,y,z),reverse=True)
    if c*(a+b)<=a*b:return a+b
    den=4*a*b*c
    return ((a*b+a*c+b*c)**2+den-1)//den
c4=5900*16
k23=6652*16
def budget(L,H):
    a,b,p,q=L;A,B,P,Q=H
    v=min(D+c4-b,D+k23-max(p,q))
    if v<=T:return v
    X=min(D+P,W(D-a,D-a,D-p))
    Y=min(D+Q,W(D-b,D-b,D-q))
    ww=W(min(D,2*D-a-b),D-a,D-b)
    for i in (0,1):
      for j in (0,1):
        base=max(X if i else 0,Y if j else 0)
        xa=0 if i else A
        yb=0 if j else B
        v=min(v,max(base,D+A+B+max(xa,yb)),
                max(base,ww,D+B+xa,D+A+yb))
    return v
todo=[((0,0,0,0),(D,D,D,D))]
n=0
while todo:
    l,h=todo.pop()
    L=list(l);H=list(h);H[0]=min(H[0],H[1]);L[1]=max(L[0],L[1])
    if L[0]>H[0] or L[1]>H[1]:continue
    n+=1
    if budget(L,H)<=T:continue
    i=max(range(4),key=lambda z:H[z]-L[z]);k=(H[i]+L[i])//2
    assert L[i]<k<H[i],(L,H,budget(L,H),T,n)
    LL=L.copy();HH=H.copy();LL[i]=HH[i]=k
    todo.append((L,HH));todo.append((LL,H))
print(T,D,n)
