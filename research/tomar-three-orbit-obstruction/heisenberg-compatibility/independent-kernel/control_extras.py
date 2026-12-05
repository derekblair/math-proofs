from independent import *
valid={}
for C in combinations(range(13),4):
    tc=[tuple(range(9*j,9*j+9)) for j in range(13) if j not in C]
    T=list(trans(tc))
    if T:
        valid[C]=(T,res(sum(tc,()),T),connected([i for j in C for i in range(9*j,9*j+9)]))

def cross(C,E):
    T,R,_=valid[C]
    U,S,_=valid[E]
    M=[sum(1<<i for i,b in enumerate(U) if len(set(a)&set(b))<=1) for a in T]
    N=[sum(1<<i for i in s) for s in S]
    return {(r,s) for r in range(len(R)) for s in range(len(S)) if all(N[s]&M[i]==N[s] for i in R[r])}
left=set(combinations(valid,2)); masks={}; orbit_type=[]
while left:
    C,E=min(left); O=orbit(C,E)
    assert O<=set(combinations(valid,2))
    left-=O
    Z=cross(C,E); orbit_type.append((len(O),len(Z))); print('pair types, sizes',C,E,len(O),len(Z))
    for a,b in O:
        masks[a,b]=len(Z)

assert orbit_type==[(6,54),(36,0),(36,0)]
S=[C for C,(_,_,conn) in valid.items() if not conn]
for A,B,C in combinations(S,3):
    if A!=S[0] or B!=S[1] or C!=S[2]: continue # all triples conjugate: GL(2,3) -> S4
    X,Y,Z=cross(A,B),cross(A,C),cross(B,C)
    count=sum((i,k) in Y and (j,k) in Z for i,j in X for k in range(len(valid[C][1])))
    assert count==0
    print('split triple',A,B,C,count)
    from collections import Counter
    for label,Z0 in (('AB',X),('AC',Y),('BC',Z)):
       print(label,*(sorted(Counter(Counter(uv[k] for uv in Z0).values()).items()) for k in range(2)))
    print('anchor intersections',len({i for i,j in X}&{i for i,k in Y}),len({j for i,j in X}&{j for j,k in Z}),len({k for i,k in Y}&{k for j,k in Z}))
