def dot(x,y): return (x&y).bit_count()&1
basis=(6,10,1,2,16,32,64)
def coords(y): return sum(dot(y,x)<<j for j,x in enumerate(basis))
def physical(z):
    x=0
    for j,y in enumerate(basis):
        if z>>j&1:x^=y
    return x
A={0,1,2,4,8,16,32,63,64,65}
assert {physical(x) for x in range(128)}==set(range(128))
assert {physical(x) for x in (0,4,8,9,10,16,32,63,64,68)}==A
s=[set() for _ in range(4)]
for y in range(128):
    k=sum((1-2*(x==63))*(1-2*dot(x,y)) for x in A)
    if k%3==0:
        u=coords(y)
        s[u&3].add(u>>2)
H={1,6,10,14,15,17,18,28,31}
J={14,18,20,22,24,26,28}
assert s==[H,J,J,{x^2 for x in J}]
assert not H&s[3] and 128-sum(map(len,s))==98
print('u98 coordinate control: one size-nine principal and three size-seven targets, final shift 2')
