"""Exact support weights of an F3 Walsh transform with up to eight occupied frequencies."""
from itertools import combinations, product

def weights(k, n=8):
    if k == 0:
        return {0}, 1
    out=set()
    classes=0
    for r in range(k):
        if (1<<r)<k: continue
        basis=tuple(1<<i for i in range(r))
        remain=tuple(x for x in range(1,1<<r) if x not in basis)
        E = k-r-1
        for rest in combinations(remain,E):
            for bits in range(1<<E):
                signs=(1,)*(r+1)+tuple(1-2*((bits>>j)&1) for j in range(E))
                supp=(0,)+basis+rest
                wh=[sum(sign*(-1)**((a&x).bit_count()%2) for sign,x in zip(signs,supp)) for a in range(1<<r)]
                out.add(sum(t%3!=0 for t in wh)*(1<<(n-r)))
                classes+=1
    return out,classes
W={}
for k in range(9):
    W[k],n=weights(k)
    print(k,n,sorted(W[k]))

# For the anisotropic rank-two phase wt(Q)=192:
# d=148-2*t-m/2, 0<=m<=28-4*t and m is even (actual distance even implies m%4==0).
# Correction of the inverse outside the four-point radical dual support is zero.
for t in (5,6,7):
    vals=[]
    for m in range(0,29-4*t,4):
        d=148-2*t-m//2
        vals.append((m,d,tuple(sorted(x for x in W[m] if abs(x-d)<=4))))
    print('t',t,vals)

# Direct 4-point inverse over F3: each entry has a unique lift to {-1,0,1}.
reps=tuple(product((0,1,-1),repeat=4))
observed={k:set() for k in range(4)}
for inp in reps:
    out=[(n+1)%3-1 for n in
         (sum(t*(-1)**((a&x).bit_count()%2) for a,t in enumerate(inp))
          for x in range(4))]
    k=sum(x!=0 for x in inp[1:])
    w=sum(x!=0 for x in out)
    C=sum(out)
    observed[k].add((w,C*C))
    if k==3 and w!=3:
        assert C*inp[1]*inp[2]*inp[3]>=1
assert observed=={0:{(0,0),(4,16)},1:{(4,0),(2,4)},2:{(2,0),(3,1)},3:{(3,9),(1,1),(4,4)}}
print('Local integer lifts:',[sorted(s) for s in observed.values()])

# Two nonzero normal columns of two terms each have hyperplane supports.
# For k in {0,16,32} of joint support: n0=n2=k, n1=64-2k.
for k in (0,16,32):
    n=64-2*k
    possibilities=[(z,x,y) for z in range(k+1) for x in range(k+1) for y in range(n+1)
                   if 4*z+2*k+x+4*n-2*y==120 and 16*z+x+4*y==56]
    assert not possibilities
# For (2,1,1) the 32 two-term support points induce three active
# normals and the other 32 have two. E - w forbids bad 3-active cases.
assert {(E-w) for w,E in observed[2]}=={-2}
assert {(w,E,E-w) for w,E in observed[3]}=={(3,9,6),(1,1,0),(4,4,0)}
assert 56-120==32*(-2)
assert 32 > 8  # hyperplane pure-character sum versus the Walsh bound

# Numerical endgame, including the exact signed changes on the 4-point L.
small=0
before_final=set()
for t in range(8):
 for m in range(0,29-4*t,4):
    h_min=8
    smallest_middle=4
    if 64-8*t-2*m < h_min+2*smallest_middle: continue
    d=148-2*t-m//2
    for w in range(t//2+1):
        z=t-2*w
        if z+w>4:continue
        target=d-4+2*z+w
        assert target==144-m//2-3*w
        if m<=8:
            assert target not in W[m]
            small+=1
            continue
        if t+m//4==6:
            assert (d,256-d,64-(64-8*t-2*m-2*4))==(136,120,56)
            continue
        before_final.add((t,m,d))
assert before_final=={(0,12,142),(0,16,140),(0,20,138),
                      (1,12,140),(1,16,138),(2,12,138)}
print('Small ternary defect candidates excluded:',small)
print('Surviving (t,m,d):',sorted(before_final))
