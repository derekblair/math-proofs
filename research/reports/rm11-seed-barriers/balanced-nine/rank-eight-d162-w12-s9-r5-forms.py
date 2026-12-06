from itertools import combinations, product, permutations
from collections import Counter

P={12,-4,-20,-36}
def ch(x,y):
    return 1-2*((x&y).bit_count()%2)
def canon(E,S):
    out=[]
    for p in permutations(range(3)):
        rows=sorted(sum(((E[j]>>i)&1)<<l for l,j in enumerate(p)) for i in range(5))
        out.append((tuple(S[j] for j in p),tuple(rows)))
    return min(out)

D={}
H=[[ch(x,y) for x in range(32)] for y in range(32)]
for E in combinations([i for i in range(32) if i.bit_count()>=2],3):
    for S in product((1,-1),repeat=3):
        a=[(-(6-2*i.bit_count()+sum(s*H[x][i] for x,s in zip(E,S)))+130)%3-1 for i in range(32)]
        B=[sum(z*t for z,t in zip(a,cy)) for cy in H]
        w=4*sum(z!=0 for z in a)
        for k in (6,8,10,12):
            h=(k-2)//2
            if all(any((-1)**(h//2+n//2)*(8*b-6*(k-2*n)) in P for n in range(h%2,k+1,2)) for b in B):
                assert w in (60,84)
                D.setdefault((k,w,canon(E,S)),(E,S))
for (k,w,_),(E,S) in sorted(D.items()):
    for p in range(1+min(2,12-k)):
        print(k,p,w,*E,*S)
