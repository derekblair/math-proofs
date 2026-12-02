
from pathlib import Path
from runpy import run_path

ROOT=Path(__file__).resolve().parent
Q=run_path(str(ROOT/'check-all-odd-17.py'))
def choices(R,B):
    rr=set(R); ids={v:j for j,C in enumerate(B) for v in C}
    for j,u in enumerate(R):
        v=R[(j+1)%len(R)]
        a,b=ids[u],ids[v]
        if a==b:continue
        W=B[3-a-b]
        for z in W:
            yield (u,v,z),tuple(Q['matching'](B[a],u)|Q['matching'](B[b],v)|Q['matching'](W,z))
def count_by_green_subsets(R,u,M):
    # Rotate to an unmatched defect to make every occupied run nonwrapping.
    i=R.index(u);R=R[i:]+R[:i];n=len(R)
    Rred={tuple(sorted((v,R[(j+1)%n]))) for j,v in enumerate(R)}
    M=[tuple(sorted(e)) for e in M]; total=0
    for mask in range(1<<len(M)):
        S={e for j,e in enumerate(M) if mask>>j&1};A=set().union(*map(set,S)) if S else set()
        D=set();j=1
        while j<n:
            if R[j] not in A:j+=1;continue
            k=j
            while k<n and R[k] in A:k+=1
            if (k-j)&1:break
            D.update(tuple(sorted((R[t],R[t+1]))) for t in range(j,k,2));j=k
        if j<n:continue
        E=(Rred-D)|S
        N={v:set() for v in R}
        for x,y in E:N[x].add(y);N[y].add(x)
        T={u};W=[u]
        while W:
            for x in N[W.pop()]-T:T.add(x);W.append(x)
        if len(T)==n:total+=1
    return total
def table(R,B):
    return {k:count_by_green_subsets(R,k[0],M) for k,M in choices(R,B)}
def ins(L,w,S):
    i=L.index(w); return L[:i]+S+L[i+1:]
roots=[Q['GREEN_TRIANGLES']+(C,) for C in Q['THIRDS']]
roots.append(((0,3,6),(9,11,13,10,14),(1,7,15,4,2,8,16,5,12)))
R=tuple(range(17));total=0
for B in roots:
    A=table(R,B)
    cells,_=Q['fixture'](B)
    assert A=={(u,v,z):c for (u,v),L,F in cells for z,c in zip(L,F)}
    total+=len(A)
    if B[-1] in Q['THIRDS']:
        for word in [(1,3,0,4,2),(1,3,0,4,6,2,5)]:
            T=(14,)+tuple(range(17,17+len(word)-1))
            S=ins(R,14,T)
            C=B[:2]+(ins(B[2],14,tuple(T[j] for j in word)),)
            assert table(S,C)==A
            total+=len(A)
print(total,'fiber counts by independent active-run subsets')

T=run_path(str(ROOT/'check-all-odd-19.py'))
R=T['R']; B=(T['A'],T['B'],T['C'])
A=table(R,B)
assert len(A)==36 and all(c%2==1 for c in A.values())
assert sorted(A[0,1,z] for z in B[1])==[3,3,3]
assert {(u,v):[A[u,v,z] for z in B[3-next(i for i,c in enumerate(B) if u in c)-next(i for i,c in enumerate(B) if v in c)]]
        for u,v,_ in A}==dict(T['exact']())
w=14
for j in range(2):
    word=(1,3,0,4,2)
    fresh=(w,)+tuple(range(len(R),len(R)+len(word)-1))
    assert R[(R.index(w)-1)%len(R)] in B[2] and R[(R.index(w)+1)%len(R)] in B[2]
    R=ins(R,w,fresh)
    B=B[:2]+(ins(B[2],w,tuple(fresh[q] for q in word)),)
    assert table(R,B)==A
print(108,'more independent counts across the order-19 seed and two successive order-23/27 lifts')
