from itertools import combinations
from scout3 import D
from quartet import deficit_matrices
from sys import stdin, argv

def maxextreme(S,limit=40):
 L=S[-1];delta=sorted(L-v for v in S[:-1]);d=delta[-1];ad={0,*delta}
 Q_size=4 if any(d in M for M in deficit_matrices(delta)) else 3
 choice=[]
 for w in range(d+1,L+1):
    k=w-d
    if k not in (1,2) and not D(k):continue
    if D(2*w-d):continue
    for a in range(L-w+1):choice.append((a,a+w,Q_size-2 if k>=2 else 0))
 if len(choice)>limit:return None
 ok=[0]*len(choice)
 for i,j in combinations(range(len(choice)),2):
    a,b,_=choice[i];c,e,_=choice[j]
    if b<=c or e<=a:
      active=2*d in ad
    elif (a<=c and e<=b) or (c<=a and b<=e):
      active=False # outer power (or equal forced chord)
    else:
      ov=min(b,e)-max(a,c)
      active=2*d-2*ov in ad and not D(2*(max(b,e)-min(a,c))-2*d)
    if active:ok[i]|=1<<j
 best=0
 def go(S,pts,X):
   nonlocal best
   best=max(best,pts.bit_count()+X)
   while S:
      bit=S&-S;S-=bit
      i=bit.bit_length()-1;a,b,x=choice[i]
      go(S&ok[i],pts|(1<<a)|(1<<b),X+x)
 go((1<<len(choice))-1,0,0)
 return best

def cap(S,p,limit=40):
 L=S[-1];delta=sorted(L-x for x in S[:-1]);E=[z for z in delta if z%2==0]
 ext=maxextreme(S,limit)
 total=0
 for d in delta:
    t=1 if 2*d not in delta else p
    if d==delta[-1] and ext is not None:
      total+=ext
      continue
    if d+1<=L and not D(d+2):
        total+=2*t*(1+sum(z//2+1<=min(d,L-d-1) and not D(z+4) for z in E))
    k=2
    while k+d<=L and D(2*k+d):k*=2
    if k+d>L:continue
    w=k+d
    use=sorted(d-z//2 for z in [0,*E] if d-z//2>=max(1,2*w-L))
    keep=[]
    for u in use:
        if not keep or u>=keep[-1]+2:keep.append(u)
    total+=4*t*min(1+len(keep),1+(L-w)//2)
 return total
if __name__=='__main__':
 limit=int(argv[1]) if len(argv)>1 else 40
 for r in stdin:
    x=list(map(int,r.split()))
    if x[3]+1>cap(x[:4],x[4],limit):print(*x)
