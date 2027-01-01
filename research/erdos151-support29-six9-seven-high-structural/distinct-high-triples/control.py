#!/usr/bin/env python3
from itertools import permutations,combinations

rows=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],
      [112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],
      [40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],
      [56,112,224,193,131,7,14,28]]
exceptional=[112,224,448,448,385,259,15,30,60]
pairs=list(combinations(range(5),2))
def edge(w,i,j):return (w[i]>>j)&1
def slots(w,f):return [i for i,x in enumerate(w) if x.bit_count()==f]
def main():
    patterns=[]
    tested=0
    for k,w in enumerate(rows+[exceptional]):
        assert all(not edge(w,i,i) for i in range(len(w)))
        assert all(edge(w,i,j)==edge(w,j,i) for i,j in combinations(range(len(w)),2))
        H=slots(w,4)
        assert all(not edge(w,i,j) for i,j in combinations(H,2))
        p=set()
        for t in permutations(range(len(w)),5):
            if all(edge(w,t[i],t[j])==int((i<2)!=(j<2)) for i,j in pairs):
                p.add(tuple(sorted(w[i].bit_count() for i in t[:2]))+tuple(sorted(w[i].bit_count() for i in t[2:])))
            tested+=1
        patterns.append(p)
        if k<7 and H:
            assert len(H)==2
            C=[i for i in range(len(w)) if all(edge(w,h,i) for h in H)]
            assert len(C)==2 and all(w[i].bit_count()==2 for i in C)
            V=set(range(len(w)))-set(H)-set(C)
            assert len(V)==4
            D=tuple(sorted(sum(edge(w,i,j) for j in V) for i in V))
            assert D==((1,1,1,1),(1,1,2,2),(2,2,2,2))[k]
    assert patterns==[set(),set(),{(3,3,3,3,4)},set(),set(),set(),set(),
                      {(3,3,4,4,4),(4,4,3,3,3)}]
    H=slots(exceptional,4); M=slots(exceptional,3)
    C=[i for i in M if all(edge(exceptional,h,i) for h in H)]
    assert len(C)==2
    paircounts=[sum(edge(exceptional,h,i) and edge(exceptional,k,i) for i in M) for h,k in combinations(H,2)]
    assert sorted(paircounts)==[2,3,3]
    V=set(M)-set(C)
    assert sorted(sum(edge(exceptional,i,j) for j in V) for i in V)==[1,1,2,2]
    HH={(0,1),(0,2),(0,3),(1,4),(2,4),(3,5),(4,5)}
    assert all({a if b==e else b for a,b in HH if e in (a,b)}=={0,4} for e in (1,2))
    print('PASS',tested,'literal five-slot injections, K2,3 type gates, noncommon-slot graphs, nonbip twin pair')
if __name__=='__main__':main()
