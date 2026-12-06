from math import isqrt
from pathlib import Path

def root_walk(q):
    nodes={};root=None
    for line in Path("certificate.txt").read_text().splitlines():
        tag,*raw=line.split(); x=list(map(int,raw))
        if tag=='root' and x[1]==q: root=x[2]
        elif tag=='node':nodes[x[0]]=x[2:2+x[1]]
    assert root is not None
    return nodes[root]

def sharp(p,X,Y,q=5):
    w=next(k for k in range(2,p) if (k*k+k+1)%p==0)
    W=1,w,w*w%p
    b0,b1=q%3,q//3
    B=(0,b0,b1); A=(0,X[0],Y[0]); C=(0,X[1],Y[1])
    def step(s,edge):
        v,e,x,y=s
        sign=1 if v==0 else -1
        new=(e+sign*B[edge])%3
        return (1-v,new,(x+sign*A[edge])%p,(y+sign*W[e if v==0 else new]*C[edge])%p)
    start=(0,0,0,0)
    assert len({step(start,k) for k in range(3)})==3
    for L in (4,8,16):
        seen={start}
        def go(x,left):
            if left==1:return any(step(x,k)==start for k in range(3))
            for j in range(3):
                y=step(x,j)
                if y in seen:continue
                seen.add(y)
                if go(y,left-1):return True
                seen.remove(y)
            return False
        if go(start,L):return None
    walk=root_walk(q)
    assert len(walk)==33
    s=(walk[0],0,0,0)
    states=[s]
    for label in walk[1:]:
        s=step(s,label)
        states.append(s)
    if s==states[0] and len(set(states[:-1]))==32:return w

if __name__=='__main__':
    p=19
    assert p%3==1 and all(p%d for d in range(2,isqrt(p)+1))
    w=sharp(p,(1,0),(3,1))
    assert w==7
    print("connected sharp dipole lift: p=19, omega=7, labels (1,0;2), (3,1;1), 2166 vertices")
