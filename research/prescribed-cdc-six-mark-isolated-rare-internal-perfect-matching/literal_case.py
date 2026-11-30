"""One exact literal case, independently rendered as an ordinary Lean check."""
from itertools import permutations,combinations
from orbit_audit import read
from pathlib import Path

def literal(E,V):
    # Direct path/branch traversal through all original h0/h1 edge conditions.
    A=[[] for _ in range(8)];D=[0]*8;Q=[]
    for a,b,k in E:
        p,q=D[a],D[b];D[a]+=1;D[b]+=1
        Q.append((a,p,b,q,k))
        A[a].append((b,p,q,k));A[b].append((a,q,p,k))
    T=[]
    for u in V:T.append((u,D[u]));D[u]+=1
    assert D==[3]*8
    h=[None]*8
    F=list(combinations(range(5),2))
    def full():
        S={0}
        for (a,b),(u,p) in zip(F,T):
            z=h[u][p];c=((z<<(2*a))^(z<<(2*b)))&255
            S|={c^v for v in S}
        return len(S)==256
    steps=[(0,-1,0,0,0)]
    for u,v,*_ in steps:
        steps.extend((w,u,ap,bp,k) for w,ap,bp,k in A[u] if w!=v)
    def rec(i,r):
        if i==8:return r==0 and full()
        v,p,x,y,k=steps[i]
        a=h[p][y] if p>=0 else None
        for q in permutations((1,2,3)):
            if a is not None and int(a!=q[x])!=k:continue
            h[v]=q
            if rec(i+1,r^(a^q[x] if k else 0)):return True
        return False
    assert rec(0,0)
    return Q,T,h,F

if __name__=='__main__':
    E,V,A=next((E,V,A) for E,V,A in read(Path(__file__).with_name('SHAPES.txt'))
               if sorted(sum(i in (a,b) for a,b,k in E) for i in range(8))==[1,1,2,2,2,2,2,2])
    Q,T,H,F=literal(E,V)
    import json
    print(json.dumps([Q,T,H,F],separators=(',',':')))
