#!/usr/bin/env python3
from itertools import combinations

rows=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],
      [112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],
      [40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],
      [56,112,224,193,131,7,14,28]]
def edge(w,i,j):return (w[i]>>j)&1
def pick(w,f):return [i for i,x in enumerate(w) if x.bit_count()==f]
def main():
    matching=0
    for w in rows:
        H=pick(w,4); L=pick(w,2); M=pick(w,3)
        if H:
            assert len(H)==2 and len([v for v in L if all(edge(w,u,v) for u in H)])==2
            continue
        A=[(i,j) for i,j in combinations(L,2) if edge(w,i,j)]
        if not A:continue
        matching+=1
        assert len(A)==2 and set(sum(A,()))==set(L)
        witnesses={}
        for i in L:
            z,=[j for j in M if edge(w,i,j)]
            witnesses[i]=z
        assert len(set(witnesses.values()))==len(L)==4
        assert all(not edge(w,witnesses[i],witnesses[j]) for i,j in A)
    assert matching==1
    for n in (4,5):
        C={tuple(sorted((i,(i+1)%n))) for i in range(n)}
        nbr=lambda i:{b if a==i else a for a,b in C if i in (a,b)}
        other=lambda e:set.union(*(nbr(i)-set(e) for i in e))
        if n==4:
            assert all(tuple(sorted(other(e))) in C for e in C)
        else:
            p=list(combinations(C,2))
            assert len(p)==10
            assert all(bool(set(e)&set(f)) or
                       len(other(e)|other(f))<4 or bool((other(e)|other(f))&(set(e)|set(f)))
                       for e,f in p)
    print('PASS ordinary h2 designated slots, unique matching receiver and distinct nonadjacent witnesses; C4/C5 gates')
if __name__=='__main__':main()
