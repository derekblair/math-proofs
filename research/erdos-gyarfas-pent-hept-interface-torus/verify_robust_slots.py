from itertools import product
def close(a,b,n):
    return (a-b)%n in (1,n-1)
s=[0,0]
for w in product(range(3),repeat=7):
    P,H,L=[{i for i,x in enumerate(w) if x==t} for t in range(3)]
    if len(P)<=2 and H and L and all(close(h,l,7) for h in H for l in L):
        raise AssertionError(w)
    if len(P)<=2 and H and L:s[0]+=1
for w in product(range(3),repeat=6):
    P,H=[{i for i,x in enumerate(w) if x==t} for t in (0,1)]
    if any(close(p,q,6) for p in P for q in P):continue
    if any(not close(h,k,6) for h in H for k in H if h!=k):continue
    c=sum(close(p,h,6) for p in P for h in H)
    assert len(P)+len(H)<=3+c,w
    s[1]+=1
assert s==[1190,144],s
print(s)
