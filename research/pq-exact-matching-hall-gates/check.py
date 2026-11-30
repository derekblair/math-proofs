"""Exact finite controls for the independent Hall gate theorem; no real keys."""
from itertools import combinations
from math import comb
from functools import reduce
from operator import or_
import json

def masks(q,b):
    return [sum(1<<i for i in I) for I in combinations(range(q),b)]
def cut(q,r,c):
    return tuple(((1<<q)-1 if r>>i & 1 else c) for i in range(q))
def match(edges):
    q=len(edges); source=[-1]*q
    def dfs(i,seen):
        bits=edges[i]
        while bits:
            bit=bits & -bits; bits^=bit
            j=bit.bit_length()-1
            if j in seen: continue
            seen.add(j)
            if source[j] == -1 or dfs(source[j],seen):
                source[j]=i; return True
        return False
    return sum(dfs(i,set()) for i in range(q))
def eligible(q,edges,A,B,axis):
    allowed=((1<<q)-1)^B
    row_masks=[row & allowed for i,row in enumerate(edges) if (A>>i & 1)==0]
    return reduce(or_,row_masks,0).bit_count() if axis=="col" else sum(x!=0 for x in row_masks)
def layout(q,k):
    chosen=[]
    for r in range(k):
        c=k-1-r
        if r<=c:
            chosen.extend((A,0,"col",k-r) for A in masks(q,r))
        else:
            chosen.extend((0,B,"row",k-c) for B in masks(q,c))
    return chosen
def all_cuts(q,k):
    return [(r,c,cut(q,r,c)) for a in range(k) for r in masks(q,a) for c in masks(q,k-1-a)]
def layout_accept(q,edges,G):
    return all(eligible(q,edges,A,B,axis)>=h for A,B,axis,h in G)
def small_all():
    q=4
    GG=[layout(q,k) for k in range(1,q+1)]
    for g in range(1<<(q*q)):
        E=tuple((g>>(i*q))&15 for i in range(q)); v=match(E)
        for k,G in enumerate(GG,1):
            assert layout_accept(q,E,G)==(v>=k)
    return 1<<(q*q)
def rank(M,p):
    M=[list(row) for row in M]; r=0
    if not M: return 0
    for c in range(len(M[0])):
        pivot=next((i for i in range(r,len(M)) if M[i][c]%p),None)
        if pivot is None: continue
        M[pivot],M[r]=M[r],M[pivot]
        z=pow(M[r][c]%p,-1,p)
        M[r]=[(x*z)%p for x in M[r]]
        for i,L in enumerate(M):
            if i!=r:
                y=L[c]
                M[i]=[(a-y*b)%p for a,b in zip(L,M[r])]
        r+=1
    return r
def check_ranks(q,G):
    n=0;p=17
    for h in sorted({x[3] for x in G}):
        for s in range(q+1):
            for J in combinations(range(1,q+1),s):
                M=[[pow(j,i,p) for i in range(h)] for j in J]
                pure=[row[1:] for row in M] if h>1 else [[] for row in M]
                assert rank(M,p)==min(s,h)
                assert rank(pure,p)==min(s,h-1)
                assert (rank(M+[[1]+[0]*(h-1)],p)==rank(M,p))==(s>=h)
                n+=1
    return n
def synthetic_project(G):
    q=8;p=17; matching=[(i,7-i) for i in range(7)]; replies=[0]*7; target=0
    for g,(A,B,axis,h) in enumerate(G):
        P=[(g*7+i*11+g*i+3)%p for i in range(h)]
        target=(target+P[0])%p
        eligible=[(i,(c if axis=="col" else r)+1) for i,(r,c) in enumerate(matching)
                  if not(A>>r & 1) and not(B>>c & 1)][:h]
        assert len(eligible)==h
        for i,x in eligible:
            w=1
            for j,y in eligible:
                if j!=i: w=(w*(-y)*pow((x-y)%p,-1,p))%p
            share=sum(P[a]*pow(x,a,p) for a in range(h))%p
            replies[i]=(replies[i]+w*share)%p
    assert sum(replies)%p==target
    return len(replies),target
def main():
    q,k=8,7; W=all_cuts(q,k); G=layout(q,k)
    assert len(W)==8008 and len(set(E for _,_,E in W))==8008
    additions=0
    for R,C,E in W:
        assert match(E)==k-1 and not layout_accept(q,E,G)
        for i,row in enumerate(E):
            for j in range(q):
                if (row>>j & 1)==0:
                    F=list(E); F[i]|=1<<j
                    assert match(F)==k
                    additions+=1
    assert len(G)==130 and sum(h for _,_,_,h in G)==614
    assert {sum((A>>i&1)==0 and (B>>j&1)==0 for A,B,_,_ in G) for i in range(q) for j in range(q)}=={93}
    types=0
    for a in range(k):
        for b in range(k-a):
            A,B=(1<<a)-1,(1<<b)-1
            for orient in ("col","row"):
                got=0
                for R,C,E in W:
                    reject=eligible(q,E,A,B,orient)<k-a-b
                    want=(A==R and B&C==B) if orient=="col" else (B==C and A&R==A)
                    assert reject==want
                    got+=reject
                want=comb(q-b,k-1-a-b) if orient=="col" else comb(q-a,k-1-a-b)
                assert got==want
                r=a if orient=="col" else k-1-b
                c=k-1-r
                nm=comb(q,r)*comb(q,c)
                assert got*min(q*(q-r)*comb(q,r),q*(q-c)*comb(q,c))<=nm*(q-a)*(q-b)
                assert got*min((c+1)*comb(q,r),(r+1)*comb(q,c))<=nm*(k-a-b)
                assert got*min(comb(q,r),comb(q,c))<=nm
                types+=1
    small=small_all()
    rank_checks=check_ranks(q,G)
    words,value=synthetic_project(G)
    print(json.dumps(dict(maximal_nonmatching=8008,all_literal_one_edge_extensions=additions,
        rectangle_types=types,small_grid_graphs=small,small_grid_policies=4,finite_field_rank_cases=rank_checks,
        independent_gates=len(G),state_words_each=93,total_records=5952,random_field_words=613,
        synthetic_roster_response_words=words,synthetic_value_mod17=value,exact_CNF_records=64*comb(14,6))))
if __name__=="__main__":
    main()
