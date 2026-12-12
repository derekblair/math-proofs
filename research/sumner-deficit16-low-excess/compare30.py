"""Compare independently inflated n31 and n30 inputs after normalization."""
from collections import Counter
import json
def bits(a):
    while a:
        l=a&-a;a^=l;yield l.bit_length()-1
def signature(x):
    A=x['adj'];O=x['out']
    def code(v,p):
        return '('+''.join(sorted(('+' if O[v]>>w&1 else '-')+code(w,v) for w in bits(A[v]) if w!=p))+')'
    P=sorted(('+' if O[0]>>v&1 else '-')+code(v,0) for v in bits(A[0]))
    return x['e'],len(A),P
hist=Counter()
for s,t in zip(open('INPUT.ndjson'),open('n30/INPUT.ndjson'),strict=True):
    e,n,P=signature(json.loads(s));f,m,Q=signature(json.loads(t))
    assert e==f and (n,m)==(31,30)
    P.remove('-()')
    assert P==Q
    assert Q.count('-()')>=11 and len(Q)>=16
    hist[e]+=1
assert dict(hist)=={2:161660,3:14350,4:11583,5:6030,6:6591}
print('same residual signatures after deleting one p singleton:',dict(sorted(hist.items())))
print('host57 witnesses separately generated, not transferred from host59')
