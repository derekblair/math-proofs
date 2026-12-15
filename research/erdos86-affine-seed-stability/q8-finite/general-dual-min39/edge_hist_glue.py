from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from fractions import Fraction
from four_face_glue_check import E4,D4
import json
sw=[0,2,1,3,4,6,5,7]
def canonical(r,h):
    a=tuple(sorted(h));b=tuple(sorted(sw[t] for t in a))
    return (r,min(a,b))
def state_index():
    return sorted({canonical(r,h) for r in (0,1) for h in combinations_with_replacement(range(8),3)})
def q4_rows(mask):
    def has(x,y):return (mask>>D4[tuple(sorted((x,y)))]&1)
    q=Counter()
    for x,y in E4:
        i=x^y;r=has(x,y)
        h=[has(x,x^j)+2*has(y,y^j)+4*has(x^j,y^j) for j in (1,2,4,8) if i!=j]
        q[canonical(r,h)]+=1
    return q
def domains():
    for r in (0,1):
        for h in combinations_with_replacement(range(7 if r else 8),7):
            if r==0 and 7 not in h:continue
            if min(h,tuple(sorted(sw[x] for x in h)))!=h:continue
            if r+sum(t&1 for t in h) not in (5,6) or r+sum((t>>1)&1 for t in h) not in (5,6):continue
            yield r,h,Counter(canonical(r,(h[i] for i in t)) for t in combinations(range(7),3))
if __name__=='__main__':
    w=json.load(open('FOUR-FACE-RATIONAL.json'))
    seek=Counter()
    for m,v in w['four']:
        for k,c in q4_rows(m).items():seek[k]+=Fraction(v)*c
    legal=[(r,h,c) for r,h,c in domains() if set(c)<=set(seek)]
    missed=set(seek)-set(k for r,h,c in legal for k in c)
    print('root legal histograms',sum(1 for _ in domains()),'positive triple types',len(seek),'weakly compatible histograms',len(legal),'uncovered triples',len(missed))
    print(sorted(missed))
