from math import isqrt
from pathlib import Path
import sys
q=7
nodes={};roots={}
for l in Path(sys.argv[1] if len(sys.argv)>1 else 'coset-7.cert').read_text().splitlines():
    tag,*s=l.split(); a=list(map(int,s))
    if tag=='root':roots[a[1]]=a[2]
    if tag=='node':nodes[a[0]]=a[2:2+a[1]]
def model(p,w,b,a):
    labels=((0,0,0),(1,0,1),(a,1,b))
    powers=[pow(w,i,p) for i in range(q)]
    def step(s,k):
        side,e,x,y=s
        d=1-2*side
        A,B,c=labels[k]
        t=(e+d*c)%q
        return 1-side,t,(x+d*A)%p,(y+d*powers[e if side==0 else t]*B)%p
    return step
def verify(p,w,b,a):
    step=model(p,w,b,a)
    root=(0,0,0,0)
    seen={root}
    code=1+7*b
    word=nodes[roots[code]]
    if len(word)!=33:return False
    path=[root]
    for k in word[1:]:path.append(step(path[-1],k))
    if path[-1]!=root or len(set(path[:-1]))!=32:return False
    def has(s,left):
        if left==1:return any(step(s,k)==root for k in range(3))
        for k in range(3):
            t=step(s,k)
            if t in seen:continue
            seen.add(t)
            ok=has(t,left-1)
            seen.remove(t)
            if ok:return True
        return False
    return all(not has(root,L) for L in (4,8,16))
p,w,b,a=43,4,2,1
assert all(p%d for d in range(2,isqrt(p)+1)) and pow(w,q,p)==1 and w!=1
assert verify(p,w,b,a)
print('connected nonabelian sharp example, quotient C7, order',2*q*p*p,'least dyadic length 32')
