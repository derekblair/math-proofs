from itertools import combinations
from collections import defaultdict
from hashlib import sha256
from bases import paley,es,PAL_RED,sanity
from literal import literal_subsets, rec_subsets, imp, satisfies

def main():
    A=paley()
    sanity(A,PAL_RED)
    E=es(A)
    keys=literal_subsets(A); assert sorted(rec_subsets(A))==keys
    domains={}; sup=defaultdict(list); constraints={}; supports={}
    for S in keys:
        q=[i for i in range(len(A)) if S>>i&1]
        supports[S]=q
        for C in combinations(q,4):
            assert any(A[u]>>v&1 for u,v in combinations(C,2))
        I={i:j for j,i in enumerate(q)}
        L=[(I[u],I[v],int((u,v)in PAL_RED)) for u,v in E if u in I and v in I]
        constraints[S]=L
        D={sum((x>>j&1)<<i for j,i in enumerate(q)) for x in range(1<<len(q)) if satisfies(L,x)}
        assert D and imp(L,len(q))
        domains[S]=D
        for r in [2,3]:
            for C in combinations(q,r):
                if any(A[u]>>v&1 for u,v in combinations(C,2)):continue
                sup[sum(1<<i for i in C)].append(S)
    final={S:set(D) for S,D in domains.items()}
    nontrivial=[]; critical=0
    for C,ST in sup.items():
        for T in ST:
            Y={y&C for y in domains[T]}
            if 0 in Y or C in Y: continue
            critical+=1
            for S in ST:
                if S&T!=C:continue
                nontrivial.append((S,T,C))
                final[S]={z for z in final[S] if any(not(z&y&C) or ((z|y)&C)==C for y in Y)}
    choice={S:min(D) for S,D in final.items()}
    for S,T,C in nontrivial:
        # Independent check: with center assignment fixed, trial the two
        # colors of center--leaf, adding unary constraints to the leaf's
        # entire original signed star system; solve by implication closure.
        good=False
        for c in (0,1):
            unary=[(i,i,c) for i,w in enumerate(supports[T])
                   if C>>w&1 and (choice[S]>>w&1)==c]
            good |= imp(constraints[T]+unary,len(supports[T]))
        assert good
    pre=sum(map(len,domains.values())); post=sum(map(len,final.values()))
    h=sha256(''.join(f'{S} {choice[S]}\n' for S in keys).encode()).hexdigest()
    print('STAR-FOREST PASS supports',len(keys),'critical',critical,'joins',len(nontrivial),
          'domains',pre,post,'selected-center-digest',h)
if __name__=='__main__':main()
