from collections import Counter
from itertools import product

def contract(k):
    # Precompute the internal-edge discounts and the literal selected lists
    # independently of the first checker; cyclic arcs are walked by slicing.
    masks=[]
    for v in product((False,True),repeat=k):
        if not any(v):continue
        j=[i for i,x in enumerate(v) if x]
        off=k-2*sum(a and b for a,b in zip(v,v[1:]+v[:1]))
        masks.append((j,off))
    C=Counter()
    for w in product((3,4,5,7),repeat=k):
        z=w+w;found=False
        for p in range(k):
            s=2
            for v in z[p:p+k-1]:
                s+=v
                if s in (8,16,32):
                    found=True;break
                if s>32:break
            if found:break
        if not found:
            for j,off in masks:
                s=off
                for i in j:s+=w[i]
                if s in (8,16,32):
                    found=True;break
        if not found:C[''.join(str(i+2) for i in sorted(w))]+=1
    return C
result={k:contract(k) for k in (5,6,7,9)}
assert result=={
    5:{'66666':1,'67799':5,'77799':5},
    6:{'666799':6,'666999':2},
    7:{'6666666':1},
    9:{'666666666':1},
}
for k,C in result.items():
    print(k,'survivormultisets',len(C))
    for a,n in sorted(C.items()): print(a,n)
