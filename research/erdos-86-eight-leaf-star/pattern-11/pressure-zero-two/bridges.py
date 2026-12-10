from itertools import combinations, permutations, product
from collections import Counter

B=tuple(x^(1<<j) for x in range(16) if x.bit_count()==2 for j in range(4,8))
N=lambda x:{x^(1<<j) for j in range(8)}
def qcounts(W):
 return Counter(y for x in W for y in N(x))
def pressure(W):
 return sum(t//2 for t in qcounts(W).values())
def orbit_representatives(m):
 H0=(1,2,4,8,*[7][:m])
 P=list(product(permutations(range(4)) if m==0 else (p+(3,) for p in permutations(range(3))),permutations(range(4,8))))
 maps=[{x:sum(1<<p[i] for i in range(8) if x>>i&1) for x in B} for a,b in P for p in (a+b,)]
 candidates=[()]
 reps=[]
 while candidates:
  seen=set()
  for W in candidates:
   if W in seen:continue
   orbit={tuple(sorted(p[x] for x in W)) for p in maps}
   assert set(orbit)<=set(candidates)
   seen|=orbit
   v=min(orbit)
   reps.append((v,pressure(H0+v)))
  candidates=[(*z,x) for z in candidates for x in B if (not z or x>z[-1]) and pressure(H0+(*z,x))<=12]
 return reps
if __name__=='__main__':
 for m in (0,1):
  for i,(W,p) in enumerate(orbit_representatives(m)):
   print(m,i,p,*W)

def extensions(m,i):
    W,p=orbit_representatives(m)[i]
    assert p==12
    base={1,2,4,8,*[7][:m],*W}
    ban=(set(B)-base)|({7,11,13,14}-base)|{16,32,64,128}
    rem=[x for x in range(256) if x.bit_count()%2 and x not in base|ban and pressure(base|{x})<=12]
    rays=[sum(1<<j for j,y in enumerate(rem) if (x^y).bit_count()>=4) for x in rem]
    def enum(R,k,Z):
        if k==0:
            yield tuple(sorted(Z))
            return
        while R.bit_count()>=k:
            bit=R&-R;R^=bit
            j=bit.bit_length()-1
            yield from enum(R&rays[j],k-1,(*Z,rem[j]))
    sets=set(enum((1<<len(rem))-1,14-len(base),()))
    group=[]
    for a,b in product(permutations(range(4)) if m==0 else (z+(3,) for z in permutations(range(3))),permutations(range(4,8))):
        perm=lambda x:sum(1<<(a+b)[j] for j in range(8) if x>>j&1)
        if {perm(x) for x in W}==set(W): group.append({x:perm(x) for x in rem})
    known=set(); reps=[]
    for Z in sorted(sets):
        if Z in known:continue
        orb={tuple(sorted(g[x] for x in Z)) for g in group}
        assert orb<=sets
        known|=orb
        reps.append(tuple(sorted(base|set(Z))))
    assert known==sets
    return reps,len(sets)

def contact_reps(m,i):
    W,p=orbit_representatives(m)[i]
    base={1,2,4,8,*[7][:m],*W}
    ban=(set(B)-base)|({7,11,13,14}-base)|{16,32,64,128}
    C=tuple(x for x in range(256) if x.bit_count()%2 and x not in base|ban and p<pressure(base|{x})<=12)
    group=[]
    for a,b in product(permutations(range(4)) if m==0 else (z+(3,) for z in permutations(range(3))),permutations(range(4,8))):
        perm=lambda x:sum(1<<(a+b)[j] for j in range(8) if x>>j&1)
        if {perm(x) for x in W}==set(W): group.append({x:perm(x) for x in C})
    V=[()]; reps=[]
    while V:
        seen=set()
        for Z in V:
            if Z in seen:continue
            orb={tuple(sorted(g[x] for x in Z)) for g in group}
            assert orb<=set(V)
            seen|=orb
            z=min(orb)
            reps.append((z,pressure(base|set(z))))
        assert seen==set(V)
        V=[(*z,x) for z in V for x in C if (not z or x>z[-1]) and pressure(base|{*z,x})<=12]
    return C,reps

if __name__=='__main__':
    print('contacts')
    for m in (0,1):
        C,R=contact_reps(m,0)
        for i,(Z,p) in enumerate(R):print(m,i,p,*Z)
