from profile import *
from chain import spectra

def p35(word):
    return sorted({m for m,b in spectra(word,odd=True)})

p=[(1,22,0,0)]
for i,(w,c) in enumerate(C,1):
    s=len(w)+1;d=int(36*(Q(17,18)*s-c))
    a= p35(refine.get(i,w)) if i not in ignore else [0]
    if max(a):
        assert {0,1,max(a)-1,max(a)}<=set(a)
        assert all(y-x<=2 for x,y in zip(a,a[1:]))
    p.append((s,d,max(a),i))
for n,want in [(38,28),(39,30),(40,31)]:
    T=64-n
    lim=143-2*n
    D={(0,b):(0,()) for b in range(lim+1)}
    for j in range(1,n+1):
        for b in range(lim+1):
            cand=[(D[j-s,b-d][0]+m,D[j-s,b-d][1]+(i,)) for s,d,m,i in p if (j-s,b-d) in D]
            if cand:D[j,b]=min(cand)
    assert D[n,lim][0]==want>=T
    print('3/5-only host',n,'minimum',want,'target',T)
