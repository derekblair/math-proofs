from itertools import product
from scout3 import D

def cap(S):
 L=S[-1];delta=sorted(L-x for x in S[:-1]);E=[z for z in delta if z%2==0]
 p=1 if not any(x+y in delta for x,y in product(delta,repeat=2)) else 2
 C=Q=0
 for d in delta:
    t=1 if 2*d not in delta else p
    if not D(d+2):
        C+=t*(1+sum(z//2+1<=d and not D(z+4) for z in E))
    k=2
    while k+d<=L and D(2*k+d):k*=2
    if k+d>L:continue
    use=sorted(d-z//2 for z in [0,*E] if d-z//2>0)
    keep=[]
    for u in use:
        if not keep or u>=keep[-1]+2:keep.append(u)
    Q+=t*(1+len(keep))
 return min(p*3*(2*(len(E)+1)+4*(len(E)+2)),2*C+4*Q),p
if __name__=='__main__':
 import sys
 N=M=0;C=[0,0,0]
 for line in sys.stdin:
    a,b,c,d,*_=map(int,line.split());A=(a,b,c,d)
    if a==1 or b-a==c-b==d-c:continue
    N+=1;K,p=cap(A)
    if d+1>K:continue
    C[p]+=1;M+=1;print(*A,p,K)
 print(N,M,C,file=sys.stderr)
