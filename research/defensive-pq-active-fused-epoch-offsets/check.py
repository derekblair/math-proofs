from itertools import product
from collections import Counter

count=0
for r in range(1,5):
    for pattern in product(range(2), repeat=r):
        rows=Counter()
        for vector in product(range(2),repeat=2*r):
            pair=list(zip(vector[::2],vector[1::2]))
            x=[a^b for a,b in pair]
            s=x[0]
            c=tuple(x[i]^s for i in range(1,r))
            v=tuple(pair[i][pattern[i]] for i in range(r))
            assert all(u^w==s for u,w in zip(x,(0,*c)))
            rows[((v,c),s)]+=1
            count+=1
        assert all(rows[k,0]==rows[k,1]==1 for k,s in rows)

# Two epochs, change exposure pattern as function of prior offset and exposure.
rows=Counter()
for a,b,c,d,e,f,g,h in product(range(2),repeat=8):
    s,ss=a^b,e^f
    w,ww=s^c^d,ss^g^h
    p,q=w^a,d
    v1=(e,f)[p]; v2=(g,h)[q]
    rows[((w,a,d,ww,v1,v2),(s,ss))]+=1
assert set(rows.values())=={1} and len(rows)==256

# Tiny durable-state reference: authenticated label must match; commit precedes output.
def step(counter, msg, crash):
    e,binding,valid=msg
    if not valid or binding!='realm/A+B/roster' or e<=counter:
        return counter, None
    return e, None if crash else e

events=[(e,b,ok) for e in (1,2) for b in ('realm/A+B/roster','foreign') for ok in (False,True)]
controls=0
for seq in product(product(events,(False,True)),repeat=3):
    counter=0; out=[]
    for msg,crash in seq:
        old=counter
        counter,v=step(counter,msg,crash)
        assert counter>=old
        if v is not None:
            assert v not in out and not crash and msg[2]
            out.append(v)
    controls+=1
print(f'PASS: {count} fixed mixed-view rows, 256 adaptive histories, {controls} monotone admission traces')
