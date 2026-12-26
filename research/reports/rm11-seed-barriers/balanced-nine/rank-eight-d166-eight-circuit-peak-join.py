from itertools import permutations

def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a

def chi(x,y):
    return 1-2*((x&y).bit_count()%2)
X=(0,1,2,4,8,16,32,63)
zs=[sum(chi(x,y)*(1 if x!=63 else -1) for x in X) for y in range(64)]
assert set(y for y in range(64) if abs(zs[y])==6)==set(X)
possible=[]
for w in range(2,7):
    for s in [-1,1]:
        a=[(8-2*x.bit_count()+s*chi(x,(1<<w)-1))%3-1 for x in range(64)]
        B=H(a)
        if all(abs(z) in {2,6,10,14,18} for z in B):
            possible.append((w,s,B))
assert [(w,s) for w,s,B in possible]==[(6,-1)]
B=possible[0][2]
assert set(y for y in range(64) if abs(B[y])==14)==set(X)

replayed=0
hist={}
for p in permutations(X):
    g=[p[0]]
    for x in p[1:7]:
        g += [z^x^p[0] for z in g]
    assert g[63]==p[7]
    # B must be 14 sigma_0 at all eight T peaks.
    vals=[(1 if zs[y]>0 else -1)*(1 if B[g[y]]>0 else -1) for y in X]
    t=sum((vals[0]!=vals[i+1])<<i for i in range(6))
    if vals[7]!=vals[0]*chi(t,63):
        continue
    replayed+=1
    R=tuple(B[g[y]]*vals[0]*chi(t,y) for y in range(64))
    inverse=H(list(R))
    zero=sum(inverse[x]==0 for x in X)
    hist[zero]=hist.get(zero,0)+1
assert replayed==40320 and hist=={8:40320}
print("40,320 peak-circuit bijections: every candidate has all eight correction sites zero.")
