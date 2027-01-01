#!/usr/bin/env python3
from itertools import combinations, permutations
E=list(combinations(range(6),2))
IDX={e:i for i,e in enumerate(E)}
P=list(permutations(range(6)))
H0=[{(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(3,5)},
    {(0,1),(0,2),(0,3),(1,4),(2,4),(3,5),(4,5)}]
rows=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],
      [112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],
      [40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],
      [56,112,224,193,131,7,14,28]]
high3=[112,224,448,448,385,259,15,30,60]
def same_hop(H,x,y):
    return any(tuple(sorted((x,z))) in H and tuple(sorted((y,z))) in H for z in range(6) if z not in (x,y))
def edge(H,a,b):return tuple(sorted((a,b))) in H
def nb(H,a):return {b for b in range(6) if edge(H,a,b)}
def mask(H):return sum(1<<IDX[x] for x in H)
def images(H):return {mask({tuple(sorted((p[a],p[b]))) for a,b in H}) for p in P}
def atlas_edge(w,a,b):return (w[a]>>b)&1
def slots(w,f):return [a for a,s in enumerate(w) if s.bit_count()==f]
def has_mid_k23(w):
    M=set(slots(w,3))
    for X in combinations(M,2):
        for Y in combinations(M-set(X),3):
            if all(atlas_edge(w,x,y) for x in X for y in Y) and all(not atlas_edge(w,a,b) for shore in (X,Y) for a,b in combinations(shore,2)):return True
    return False
def main():
    r=[images(H) for H in H0]
    assert not r[0]&r[1]
    actual=set()
    for x in range(7,10):
        for hh in combinations(E,x):
            H=set(hh); N=[nb(H,i) for i in range(6)]
            if any(len(n)>3 for n in N) or any(N[i]&N[j] for i,j in H):continue
            if any(len(N[i]&N[j])>=3 for i,j in E):continue
            actual.add(mask(H))
    assert actual==r[0]|r[1]
    print('exact seven-edge high orbit sizes:',list(map(len,r)),'none with eight/nine')
    assert [ {e for e in E if e not in H and not same_hop(H,*e)} for H in H0]==[{(2,5),(3,4)},set()]
    H=H0[0]
    assert any({tuple(sorted((p[a],p[b]))) for a,b in H}==H and tuple(sorted((p[2],p[5])))==(3,4) for p in P)
    assert not any(has_mid_k23(w) for w in rows)
    for w in rows:
        Y=slots(w,4)
        if not Y:continue
        assert len(Y)==2 and not atlas_edge(w,*Y)
        assert (w[Y[0]]|w[Y[1]]).bit_count()==6
        assert len([i for i in slots(w,2) if all(atlas_edge(w,j,i) for j in Y)])==2
    Y=slots(high3,4)
    assert Y==[6,7,8] and not any(atlas_edge(high3,*ab) for ab in combinations(Y,2))
    trace=[tuple(y for y in Y if atlas_edge(high3,x,y)) for x in slots(high3,3)]
    assert trace==[(6,),(6,7),(6,7,8),(6,7,8),(7,8),(8,)]
    for z,excluded,remaining in permutations(Y):
        cnt=sum(z in S and excluded not in S for S in trace)
        assert (cnt==2)==(remaining==7)
        assert sum(z in S and excluded not in S and remaining not in S for S in trace)<=1
    for u,V in ((2,{1,3}),(5,{0,4})):
        other=5 if u==2 else 2
        assert nb(H,u)&nb(H,other)==set()
        assert all(not edge(H,u,z) and same_hop(H,u,z) for z in V)
        assert all(edge(H,other,z) for z in V)
        assert nb(H,u)|V|{other,u}==set(range(6))
    for pair,base,a in (({1,2},{0,4,5},0),({0,5},{1,2,3},1)):
        J=H|{(2,5)}
        assert all(edge(J,x,y) for x in pair for y in base)
        assert not any(edge(J,x,y) for shore in (pair,base) for x,y in combinations(shore,2))
    assert len(nb(H,3))==len(nb(H,4))==2
    assert nb(H,3)=={0,5} and nb(H,4)=={1,2}
    T0=[tuple(z for z in (1,2,3) if any(y in S and z==j for y,j in ((6,1),(7,3),(8,2)))) for S in trace]
    T1=[tuple(z for z in (0,4,5) if any(y in S and z==j for y,j in ((6,0),(7,4),(8,5)))) for S in trace]
    assert {S for S in T0 if 3 in S}=={(1,3),(2,3),(1,2,3)}
    assert {S for S in T1 if 4 in S}=={(0,4),(4,5),(0,4,5)}
    assert 4+4-6==2 and 2+2>3
    print('PASS seven ordinary charts, exceptional traces, middle-pair symmetry, forbidden K2,3 gates and distinct-witness arithmetic')
if __name__=='__main__': main()
