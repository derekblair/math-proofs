from itertools import combinations, product

def walsh(a):
    return [sum(t*(-1)**((x&y).bit_count()%2) for x,t in enumerate(a))
            for y in range(len(a))]

hits=0
for x,y in combinations([i for i in range(32) if i.bit_count()>=2],2):
    for p,q in product((1,-1),repeat=2):
        spectrum=[0]*32
        for t in (0,1,2,4,8,16):
            spectrum[t]=1
        spectrum[x],spectrum[y]=p,q
        a=[(-t+1)%3-1 for t in walsh(spectrum)]
        B=walsh(a)
        if sum(t!=0 for t in a)!=13 or not set(B)<=set(range(-9,10,2)):
            continue
        assert sorted(B)==[-5]*8+[3]*24
        pts=[i for i,t in enumerate(B) if t==-5]
        span={0}
        for i in pts:
            span|={s^i^pts[0] for s in span}
        assert len(span)==32
        hits+=1
assert hits==10
pal={12,-4,-20,-36}
assert [10-2*n for n in range(0,11,2)
        if (8*(-5)-6*(10-2*n))*(-1)**(n//2) in pal]==[-6,-10]
print('10 normalized weight-52 rows, all eight peaks span the rank-five hull')
