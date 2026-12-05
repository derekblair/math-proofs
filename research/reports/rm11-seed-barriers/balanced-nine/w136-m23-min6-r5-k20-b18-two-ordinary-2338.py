from itertools import product
def wal(f):return [sum(a*(-1)**((x&y).bit_count()%2) for x,a in enumerate(f)) for y in range(len(f))]
F=[(1-t)%3-1 for t in wal([int(x==0 or x.bit_count()==1) for x in range(32)])]
A=[4*t for t in wal(F)]
P=(6,-2,-10,-18)
G=[y for y,a in enumerate(A) if a==36]
assert set(G)=={15,23,27,29,30,31}
assert {31^y for y in G if y!=31}=={1,2,4,8,16}
opts={}
for v in (-2,2):
 opts[v]=[(t,s) for t,s in product(range(-20,21,2),(-1,1)) if s*(36-3*t) in P and s*(t-2*v) in (-2,6)]
assert opts=={-2:[],2:[(6,-1),(10,1)]}
assert all(any(2*f*(-1)**((x&y).bit_count()%2)==-2 for y in G) for x,f in enumerate(F) if f)
assert not F[0]
print('exact two-ordinary-site obstruction: all 21 aligned cosets excluded')
