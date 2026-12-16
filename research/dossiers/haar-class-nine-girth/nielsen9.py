from replay9 import EXPECTED, reduce, magnus
from collections import deque

def canon(w):
    if not w: return w
    return min(z[i:]+z[:i] for z in (w,w[::-1]) for i in range(len(w)))

def apply(w,a,b):
    d={"1":a+"0","2":b+"0","-1":"0"+a[::-1],"-2":"0"+b[::-1]}
    return canon(reduce("".join(d[("-" if i%2 else "")+x] for i,x in enumerate(w) if x!="0")))

# The strings '10','20' encode a,b. Build substitutions with either
# left or right multiplication by the other generator or its inverse.
a,b="10","20"
maps=[]
for x,y in [(a,b),(b,a)]:
    for z in [y,y[::-1]]:
        maps.extend([(x+z,y),(z+x,y)] if x==a else [(y,x+z),(y,z+x)])
maps.extend([(a[::-1],b),(a,b[::-1]),(b,a)])
# apply expects the final '0' already represented; encode the inverse by reversal.
def run():
    start=canon(EXPECTED)
    seen={start}
    queue=deque([(start,0)])
    best=start
    while queue:
        w,d=queue.popleft()
        if len(w)<len(best):best=w
        if d>=5:continue
        for x,y in maps:
            dct={"1":x,"2":y,"-1":x[::-1],"-2":y[::-1]}
            t=canon(reduce("".join(dct[("-" if i%2 else "")+z] for i,z in enumerate(w) if z!="0")))
            if t and len(t)<=108 and t not in seen:
                seen.add(t);queue.append((t,d+1))
    assert magnus(best,9)=={"":1}
    print("Nielsen neighborhood:",len(seen),"best",len(best),best)
if __name__=="__main__":run()
