from itertools import product
def H(a):
    return [sum(t*(-1)**((x&y).bit_count()%2) for x,t in enumerate(a))
            for y in range(len(a))]
tr=[((v+1)%3)-1 for v in H((1,1,1,0))]
A=[32*v for v in H(tr)]
assert A==[32,32,32,-96]
palette=(6,-2,-10,-18)
def T_allowed(a):
    values=set()
    for t in range(-27,28):
        if t%4!=2:continue
        for sigma in (-1,1):
            if (sigma*t)%8==6 and any(a==3*t+sigma*b for b in palette):
                values.add(t)
    return values
assert T_allowed(32)=={10,14}
assert T_allowed(-96)=={-26}
inversions=[H([26,-a,-b,-c])[0] for a,b,c in product((10,14),repeat=3)]
assert max(inversions)==-4
print("A=(32,32,32,-96); three positive values 10/14, peak negative -26; all eight fiber counts are negative")
assert T_allowed(-64)=={-18,-22}
assert T_allowed(64)=={18,22}
assert list(map(abs,H((-1,-1,-1,1))))==[2,2,2,2]
assert min(sum(map(abs,H((*a,b)))) for a in product((-18,-22),repeat=3) for b in (18,22))==144
print("Full-support four-site plane needs at least 36 local correction terms")
assert T_allowed(-80)=={-26}
assert T_allowed(16)=={2,6}
assert T_allowed(48)=={10,14,18,22}
from itertools import combinations
profiles=set()
basis=(0,1,2,4)
for extra in combinations(set(range(8))-set(basis),1):
    for sign in (-1,1):
        v=[0]*8
        for x in basis:v[x]=1
        v[extra[0]]=sign
        tr=[((-z+1)%3)-1 for z in H(v)]
        if sum(z!=0 for z in tr)==7:profiles.add(tuple(sorted(16*z for z in H(tr))))
assert profiles=={(-80,16,16,16,16,48,48,48)}
assert 26-4*min(T_allowed(16))-3*min(T_allowed(48))==-12
print("Five-site centered weight 112 again forces a negative fiber count")
