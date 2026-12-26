def dot(x,y):return (x&y).bit_count()&1
basis=(6,10,1,2,16,32,64)
def coord_of_character(y): return sum(dot(y,x)<<j for j,x in enumerate(basis))
def physical(z):
    x=0
    for i,y in enumerate(basis):
        if z>>i&1:x^=y
    return x
A=(0,1,2,4,8,14,16,17,32,64)
assert len({physical(x) for x in range(128)})==128
assert {i for i in range(128) if physical(i) in A}=={0,4,8,9,10,11,16,20,32,64}
q=[set() for _ in range(4)]
for y in range(128):
    s=sum((1-2*(x==14))*(1-2*dot(x,y)) for x in A)
    if s%3==0:
        u=coord_of_character(y)
        q[u&3].add(u>>2)
j={3,6,7,8,16,25,26,28,29}
assert q==[j,j,j,{x^2 for x in j}]
assert not j&q[3]
print('u92 coordinate control: four size-nine targets, fourth translated by 2, disjoint from first')
