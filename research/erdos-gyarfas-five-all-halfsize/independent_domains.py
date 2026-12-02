from itertools import product,combinations
from scout3 import D

def domains():
    points=set(range(3,133))
    one={x for x in points if D(x)}
    two={x for x in points if D(x+1)}
    assert not(one&two)
    out=set()
    for a,b in product(one,two):
        for c,d in combinations(sorted(points-{a,b}),2):
            S=tuple(sorted((a,b,c,d))); u,v,w,L=S
            if L<26 or v-u==w-v==L-w:continue
            if any(D(x+2) for x in S):continue
            e=sum(x%2==L%2 for x in S[:3])
            if e>2 or L+1>6*(2*(e+1)+4*(e+2)):continue
            if not any(D(x+y+1) for x,y in combinations(S,2)):continue
            out.add(S)
    return sorted(out)
if __name__=='__main__':
    for S in domains(): print(*S)
