from fractions import Fraction as F
from itertools import combinations,product

def code(n,E):
    V=range(n)
    for s in product(range(3),repeat=n):
        D={j for j in V if s[j]==1};U={j for j in V if s[j]==2}
        if any((j,i) in E and j not in D for i in D for j in V):continue
        if any((i,j) in E and j not in U for i in U for j in V):continue
        if any((i,j) not in E for i in D for j in U):continue
        yield frozenset(D),frozenset(U)

def anchor_audit():
    for n in range(6):
        P=list(combinations(range(n),2)); count=0;maxval=0
        for mask in range(1<<len(P)):
            E={x for i,x in enumerate(P) if mask>>i&1}
            if any((a,d) not in E for a,b in E for c,d in E if b==c):continue
            count+=1
            C=list(code(n,E));maxval=max(maxval,len(C))
            if n:
                cut=n-1; e={(a,b) for a,b in E if b!=cut}
                C0=set(code(n-1,e))
                special=(frozenset(a for a,b in E if b==cut),frozenset())
                emitted=set()
                for a,b in C:
                    g=(a-{cut},b-{cut});assert g in C0
                    token=('exception',) if cut in a and g==special else (g,cut in a or cut in b)
                    assert token not in emitted
                    emitted.add(token)
                assert len(C)<=2*len(C0)+1
        assert maxval==2**(n+1)-1
        print(f'{n} anchors: {count} forward comparability encodings, sharp maximum {maxval} signed profiles.')

def coeff(role,x):
    if role is None:return F(1),F(0)
    c,d=role
    return (d-c,F(0)) if x<=c else (d,F(-1))

def integral(poly,l,h):
    return sum(q*(h**(i+1)-l**(i+1))/(i+1) for i,q in enumerate(poly))

def compare(a,b,x,y):
    cuts=sorted({a,b}|{u[0] for u in [x,y] if u is not None and a<u[0]<b})
    xmass=ymass=cross=F(0)
    for l,h in reversed(list(zip(cuts,cuts[1:]))):
        x0,x1=coeff(x,(l+h)/2);y0,y1=coeff(y,(l+h)/2)
        ypoly=[ymass+y0*h+y1*h*h/2,-y0,-y1/2]
        mult=[F(0)]*4
        for i,v in enumerate([x0,x1]):
            for j,w in enumerate(ypoly):mult[i+j]+=v*w
        cross += integral(mult,l,h)
        xmass += integral([x0,x1],l,h)
        ymass += integral([y0,y1],l,h)
    return cross/(xmass*ymass)

def role_audit():
    vals=list(map(F,range(8)))
    total=0; low=F(1); high=F(0)
    for a,b in combinations(vals,2):
        P=[None]+[(c,d) for c,d in combinations(vals,2) if a<=c and b<=d]
        for x,y in product(P,repeat=2):
            p=compare(a,b,x,y)
            assert F(1,3)<=p<=F(2,3)
            total+=1;low=min(low,p);high=max(high,p)
    print(f'{total} exact rational role comparisons; minimum {low}, maximum {high}, no violations.')

if __name__=='__main__':
    anchor_audit();role_audit()
