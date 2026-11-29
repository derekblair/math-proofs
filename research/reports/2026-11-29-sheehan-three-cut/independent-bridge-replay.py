from itertools import combinations
from functools import lru_cache

def edge(a,b): return tuple(sorted((a,b)))
def path(L): return {edge(u,v) for u,v in zip(L,L[1:])}
def cycle(L): return path(L+[L[0]])
def match(E,S):
    S=set(S)
    if not S:return True
    a=min(S)
    return any(edge(a,b) in E and match(E,S-{a,b}) for b in S-{a})
def no_intervals(R,B):
    n=len(R)
    return all(not match(B,{R[(i+j)%n] for j in range(k)})
               for i in range(n) for k in range(2,n+1,2))
def paths(E,V,a,b):
    V=frozenset(V)
    def go(L,S):
        if not S:
            if L[-1]==b:yield L
        elif L[-1]!=b:
            for x in sorted(S):
                if edge(L[-1],x) in E:yield from go(L+[x],S-{x})
    yield from go([a],V-{a})
def rooted_cycles(E,V):
    a=min(V)
    for b in sorted(V-{a}):
        for L in paths(E,V,a,b):
            if L[1]<b and edge(a,b) in E:yield cycle(L)
def connected_components(V,E):
    V=set(V);out=[]
    while V:
        C={min(V)}
        while True:
            D=C|{v for u,v in E if u in C}|{u for u,v in E if v in C}
            if C==D:break
            C=D
        V-=C;out.append(C)
    return out

R=list(range(15))
B=set().union(*(cycle(list(C)) for C in [(0,2,6,1,5),(3,9,11,4,12),(7,10,13,8,14)]))
assert not cycle(R)&B and no_intervals(R,B)
J1,J2=[3,4,5],[9,10,11,12]
A1,A2=[6,7,8],[13,14,0,1,2]
M={(0,2),(1,6),(7,14),(8,13)}
assert M<=B and len({v for p in M for v in p})==len(A1+A2)
K=set(A1+A2); a,b,c,d=2,6,8,13; O=path(A1)|path(A2)|M
def p(P):return tuple(sorted(edge(*x) for x in P))
Q=[p([(a,b),(c,d)]),p([(a,d),(b,c)]),p([(a,c),(b,d)])]
counts={s:[] for s in Q}
for E in combinations(O,len(K)-2):
    D={u:sum(u in e for e in E) for u in K}
    if any(D[u]!=(1 if u in {a,b,c,d} else 2) for u in K):continue
    C=connected_components(K,E)
    if len(C)!=2:continue
    key=p([tuple(k&{a,b,c,d}) for k in C])
    counts[key].append(set(E))
bridge2=path([b]+J1[::-1]+J2+[d])
bridge1=path([b]+J1[::-1]+J2[::-1]+[c])
orig=path([a]+J1+[b])|path([c]+J2+[d])
assert bridge1<=cycle(R)|B and bridge2<=cycle(R)|B
F0=[X|orig for q in Q[1:] for X in counts[q]]
F1=[path(L)|bridge1 for L in paths(O,K,b,c)]
F2=[path(L)|bridge2 for L in paths(O,K,b,d)]
U={frozenset(X) for X in rooted_cycles(cycle(R)|B,set(R))}
TT=[len(counts[q]) for q in Q]
HH=[len(F0),len(F1),len(F2)]
assert len({frozenset(X) for X in F0+F1+F2})==sum(HH)
assert all(frozenset(X) in U for X in F0+F1+F2)
assert cycle(R) in F0 and sum(HH)%2==0
print('dual fixture:',TT,HH,'total graph cycles',len(U))
for e in [(a,b),(c,d),(a,d),(b,c),(a,c),(b,d)]:
    print(e,len(list(paths(O,K,*e))))
for X in F1+F2:
    print(next(L for stop in set(R)-{a} for L in paths(X,set(R),a,stop) if edge(a,stop) in X));break

B=set().union(*(cycle(list(C)) for C in [(0,2,5,1,6),(3,9,11,4,10),(7,12,14,8,13)]))
assert not cycle(R)&B and no_intervals(R,B)
I,J=[0,1,2],list(range(3,15))
z,w=1,5
E=path(I)|{(0,2)}
assert [len(list(paths(E,set(I),*q))) for q in [(0,2),(0,1),(1,2)]]==[1,1,1]
A=[14,8,9,3,4,10,11,12,13,7,6,5]
assert set(A)==set(J) and path(A)<=path(J)|B and edge(z,w) in B
H=cycle([0,2,1]+A[::-1])
assert H<=cycle(R)|B and H!=cycle(R)
print('interior bridge fixture exact and distinguishes the matched interval rule')
