"""Independent direct signed-carry verifier against the public suffix atlas.

The direct recurrence is the one covered by SignedSlitRows.lean. This
finite cross-check is Python, not a Lean proof linking every chart.
"""
from itertools import combinations
from pathlib import Path
import sys

def direct(data, i, j, origin, start, word):
    m,D,_,zero,T,Tinv,_ = data
    at=lambda E,x: tuple(sum(a*b for a,b in zip(r,x))%m for r in E)
    s,r,u,v,c = 0,origin,0,0,zero
    start=tuple(start)
    P=[(s,r,(u,v,*c))]
    for label in word:
        if label==1 and s==0:
            c=tuple((n+u*a+v*b+f)%m for n,a,b,f in zip(start,i,j,at(T,c)))
            u+=int(r==0)
            v+=int(r==1)
        elif label==1:
            u-=int(r==0)
            v-=int(r==1)
            c=at(Tinv,tuple((f-n-u*a-v*b)%m for f,n,a,b in zip(c,start,i,j)))
        elif label==2:
            assert s==r
            r^=1
        s^=1
        P.append((s,r,(u,v,*c)))
    assert P[0][:2]==P[-1][:2]
    differences=set()
    for p,q in combinations(P[:-1],2):
        if p[:2]!=q[:2]:continue
        t=tuple(x-y for x,y in zip(p[2],q[2]))
        assert any(t)
        differences.add(max(t,tuple(-x for x in t)))
    return P[-1][2],sorted(differences)

def main():
    atlas=Path(sys.argv[1]).resolve()
    source=atlas/'verify.py'
    text=source.read_text()
    old='return P[-1][2],sorted(Q)'
    assert text.count(old)==1
    count=0
    pairs=0
    def compare(data,i,j,origin,start,w,v):
        nonlocal count,pairs
        assert direct(data,i,j,origin,start,w)==v
        count+=1
        pairs+=len(v[1])
    text=text.replace(old,'result=P[-1][2],sorted(Q)\n        compare(data,i,j,origin,start,w,result)\n        return result')
    prior=sys.argv
    try:
        sys.argv=[str(source)]
        exec(compile(text,str(source),'exec'),dict(__name__='__main__',__file__=str(source),compare=compare))
    finally:
        sys.argv=prior
    print('PASS direct symbolic profiles',count,'same-site collision sets',pairs)
    assert count==647

if __name__=='__main__':
    main()
