from itertools import product
def rep(P,k):
    x={0}
    for j in range(k):x={a+b for a in x for b in P}
    return x
n=0
for M in range(1,31):
    for k in range(max(1,M-2),max(1,M-2)+5):
        assert rep({0,1,M-1,M},k)==set(range(k*M+1))
        c=(M-1)*max(M-2,0)
        assert set(range(k*M-c+1))<=rep({0,1,M},k)
        n+=1
nd=0
D={1<<i for i in range(2,16)}
for u,v,cx,cy,(t,dl) in product(sorted(D),sorted(D),range(12),range(12),[(3,0),(4,1),(4,0)]):
    C=cx+cy
    if not (u<v and u>2*t+C+2*dl):continue
    lo=u+v-2*t-C-2*dl
    hi=u+v-2*t
    assert lo>v and hi+C<=2*v-2*t
    nd+=1

# Literal graph demonstration of the extrema increments (shape only; not D-avoidance).
E=[('p','x0'),('p','y0'),('q','x1'),('q','y1'),('x2','y2')]
for a in 'xy':
    E += [(a+str(i),a+str(j)) for i,j in ((0,1),(0,2),(1,2))]
G={}
for a,b in E:G.setdefault(a,set()).add(b);G.setdefault(b,set()).add(a)
def lens(x,seen,l):
    if x=='q':
        yield l
        return
    for y in G[x]-seen:yield from lens(y,seen|{y},l+1)
P=set(lens('p',{'p'},0))
assert P=={3,4,5,6,7}
assert all(len(N)==(2 if v in 'pq' else 3) for v,N in G.items())
print(f'PASS: {n} both-end and one-end interval controls, {nd} upper-fringe inequalities, and a literal cubic-triangle marked tile')
