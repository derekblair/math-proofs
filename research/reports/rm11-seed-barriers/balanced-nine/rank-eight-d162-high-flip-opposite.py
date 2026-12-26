import re,sys
from collections import Counter
assert len(sys.argv)==4
shapes=[];pins=[]
for file,num in zip(sys.argv[1:],(6702,3011,70262)):
    result=[]
    for line in open(file):
        x={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)}
        result.append((x['k'],x['w'],x['pins']))
    assert len(result)==num
    shapes.append(Counter((k,w) for k,w,_ in result))
    c=Counter()
    for k,w,v in result:c[k,w]+=v
    pins.append(c)
A,B,C=shapes;PA,PB,PC=pins
assert all(k>1 for k,w in A)
assert all(k for k,w in B)
assert A[4,70]==100 and not PA[4,70]
assert sum(v for (k,w),v in PA.items() if k==2)==0
for k,w in [(3,67),(2,64),(2,112)]:assert not A[k,w]
assert not B[1,57] and not PB[2,60]
for k,w in [(0,86),(0,68),(0,110),(0,62),(1,65)]:assert not C[k,w]
for k,w in [(1,83),(0,80),(2,68)]:assert not PC[k,w]
print("All necessary opposite targets fail a scalar test or an applicable sign/phase screen.")
