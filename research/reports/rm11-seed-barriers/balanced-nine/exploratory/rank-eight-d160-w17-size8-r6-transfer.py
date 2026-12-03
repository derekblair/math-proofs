#!/usr/bin/env python3
"""Check the exact table of monotone opposite-slice transfers."""
# key: (opposite corrections, centered spatial weight).
# value: previously replayed maximum total pair count. The checker at
# that cap allows every j' from zero through min(cap, corrections).
old14 = {}
for p in range(8):
    for local in (7,9,11,13):
        k=14-p-local;w=57-3*p
        if 0<=k<=5 and (local!=7 or p>=2):
            old14[k,w]=p
new17 = {}
for k in (13,15,17):
    for p in range(18-k):
        new17[17-k-p,60-3*p]=p
for w,k,cap in [(94,12,3),(94,14,2),(94,16,1),(88,14,3),(88,16,1)]:
    checks=[]
    for p in range(cap+1):
        q=(17-k-p,145-3*p-w)
        assert max(old14.get(q,-1),new17.get(q,-1))>=p
        checks.append((p,*q,old14.get(q,-1),new17.get(q,-1)))
    print(w,k,checks)
