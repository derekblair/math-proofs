from random import Random
from collections import Counter
from controls import realaug
from residual import blocks,color
from pencil import valid_kts
_,_,T,W=realaug()
assert valid_kts(T)
M=[sum(1<<x for x in t) for t in T]
F=(1<<27)-1
samples=[row for C in W.values() for row in C]
rng=Random(20261129)
counts=Counter()
for i in range(1600):
    row=list(rng.choice(samples));rng.shuffle(row)
    q=rng.randrange(8);h=rng.randrange(min(q,7-q)+1)
    prefix,row=row[q:],row[:q]
    E=[tuple([b]+rng.sample([c for c in blocks(color(b)) if c!=b],rng.randrange(2,9) if j<h else rng.randrange(2)))
       for j,b in enumerate(row)]
    assert q+sum(len(v)>2 for v in E)<=7
    def go(j,mask):
        if j==q:return int(mask==F)
        return sum(go(j+1,mask|M[v]) for v in E[j] if not (mask&M[v]))
    n=go(0,sum(M[b] for b in prefix))
    assert 1<=n<=(1 if q<=3 else 2)
    counts[q,h,n]+=1
print("PASS",sum(counts.values()),"triple-backed planted exact mixed-row controls;",
      sum(v for (_,h,_),v in counts.items() if h>0),"with nonbinary coordinates;",
      sum(v for (_,_,n),v in counts.items() if n==2),"with two valid completions")

# Find a real two-completion coordinate slice. Baseline is a row already
# present in the assigned-three fixture's known projection.
found=None
for C in W.values():
    for baseline in C:
        row=tuple(sorted(baseline))
        CS=[color(b) for b in row]
        def find(k,mask,changes,A):
            if changes>6:return
            if k==9:
                if changes: return tuple(A)
                return
            for b in blocks(CS[k]):
                if not (M[b]&mask):
                    ans=find(k+1,mask|M[b],changes+(b!=row[k]),A+[b])
                    if ans:return ans
        alt=find(0,0,0,[])
        if alt:
            found=row,alt
            break
    if found:break
assert found,"no actual two-completion planted pair"
row,alt=found
C=[i for i in range(9) if row[i]!=alt[i]]
prefix=sum(M[b] for j,b in enumerate(row) if j not in C)
Q=[(row[j],alt[j]) for j in C]
for h in range(1,min(len(C),7-len(C))+1):
    E=[v+tuple(rng.sample([b for b in blocks(color(v[0])) if b not in v],4)) if j<h else v for j,v in enumerate(Q)]
    from itertools import product
    val=0
    for v in product(*E):
        mask=prefix
        for b in v:
            if M[b]&mask:break
            mask|=M[b]
        else:
            val+=mask==F
    assert val==2
    print("PASS exactly two completions in planted genuine row slice",len(C),h,row,alt)
