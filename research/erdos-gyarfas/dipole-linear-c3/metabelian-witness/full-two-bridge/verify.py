"""Actual marked-edge walks in one/two cyclic rail components."""
from itertools import product
N=[(-1,'01010212'),(0,'0202'),(1,'0212'),(2,'1212'),(3,'01012021')]
FAR='0101212010101202'
def iterate(w,V,Vi,period,start=(0,0,(0,0)),mark=(1,1)):
    def norm(z): return z%period if period else z
    def plus(x,k): return x[0],norm(x[1]+k)
    v=start;vs=[v]
    for c in w:
        s,r,x=v
        if c=='1':x=plus(x,(1-2*s)*mark[r])
        elif c=='2':
            if not s and r:x=V(x)
            if s and not r:x=Vi(x)
            r=1-r
        s=1-s;v=s,r,x;vs.append(v)
    assert vs[-1]==vs[0],(w,period,vs)
    assert len(set(vs[:-1]))==len(w),(w,period,vs)
    return vs
def t(c,m):
    norm=lambda k: k%m if m else k
    return (lambda x:(x[0],norm(x[1]+c)),lambda x:(x[0],norm(x[1]-c)))
def rf(c,m):
    norm=lambda k: k%m if m else k
    f=lambda x:(x[0],norm(c-x[1]))
    return f,f
for c,w in N:
    X=iterate(w,*t(c,0),0)
    assert max(abs(x[2][1]-y[2][1]) for x in X[:-1] for y in X[:-1] if x[:2]==y[:2])<=2
    for m in range(3,128):iterate(w,*t(c,m),m)
X=iterate(FAR,*t(100,0),0)
assert len(FAR)==16 and set(i[2][1] for i in X[:-1] if i[:2]==(0,0))=={0,-1,-2,97,98,99}
for m in range(4,128):
    for c in range(m):
        if c in {z%m for z,_ in N}:continue
        iterate(FAR,*t(c,m),m)
for m in range(3,32):
    for c in range(m):iterate('2020' if c==0 else '20202020',*rf(c,m),m)
iterate('21020101',*t(7,3),3)
for m in [2,4]:iterate('01'*m,*t(0,m),m)
# Moving rectangle uses two actual orbit labels; sign of B and V independent.
for m in [0,*range(4,40)]:
    norm=lambda k:k%m if m else k
    for b,e in product([-1,1],repeat=2):
        f=lambda x:(1-x[0],norm(e*x[1]))
        sa=b==-1
        ta=b*e==-1
        w=('10' if sa else '01')*2 + '212' + ('10' if ta else '01')*3 + '202'
        iterate(w,f,f,m,mark=(1,b))
print('Five near translations, far C16, both reflections, m=2/3/4, four moving orientations: PASS')
