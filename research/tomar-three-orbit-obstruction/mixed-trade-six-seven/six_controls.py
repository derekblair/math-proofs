from itertools import combinations
from random import Random
from controls import independent_classes,independent_full,normalized,realaug,plus,neg
from orbits import classes
from plan import CAP,geometry
from residual import OFF,blocks,byLine,color,edge,r,validate
from six import six,matchings

def shift_fixture(L,max_nodes=250_000):
    # Exact fit attempt with bounded failure, no conclusion when search exhausts the budget.
    rng=Random(723)
    degree={l:sum(len(OFF[l]&OFF[m]) for m in L if m!=l) for l in L}
    L=list(sorted(L,key=lambda l:-degree[l]))
    steps=[(l,c) for l in L for c in sorted(OFF[l])]
    S={}
    nodes=0
    def visit(k):
        nonlocal nodes
        if k==len(steps):return True
        nodes+=1
        if nodes>max_nodes: return False
        l,c=steps[k]; opts=list(range(9)); rng.shuffle(opts)
        if c==min(OFF[l]): opts=[0] # each line's row translation is free
        possible=[(d,u) for (m,d),u in S.items() if m==l]
        prior=[(m,u) for (m,d),u in S.items() if d==c and m!=l]
        denied={plus(v,plus(b,neg(a))) for d,v in possible
                for m,b in prior if (a:=S.get((m,d))) is not None}
        for u in opts:
            if u in denied: continue
            S[l,c]=u
            if visit(k+1):return True
            del S[l,c]
        return False
    if not visit(0):return None
    planted={l:tuple(tuple(9*c+plus(z,S[l,c]) for c in sorted(OFF[l])) for z in range(9))
             for l in L}
    E=byLine(planted.values())
    assert validate(L,E)
    return E,planted,nodes

def real_negative(L,EE,T,W):
    # Build residue from some known valid projections and independent pair deficits.
    E={edge(a,b) for k,C in W.items() if k in L for row in C for a,b in combinations(row,2)}
    for c,d in combinations(range(13),2):
        k=r(L,c,d)
        if k==0:continue
        A,B=blocks(c),blocks(d)
        left={a:k-sum(edge(a,b) in E for b in B) for a in A}
        right={b:k-sum(edge(a,b) in E for a in A) for b in B}
        assert min(*left.values(),*right.values())>=0
        def rec(cols):
            if not cols:return ()
            a,*tail=cols
            o=[b for b in B if right[b] and edge(a,b) in EE-E]
            for F in combinations(o,left[a]):
                for b in F:right[b]-=1
                R=rec(tail)
                for b in F:right[b]+=1
                if R is not None:return tuple(edge(a,b) for b in F)+R
            return None
        q=rec([a for a in A if left[a]]); assert q is not None
        E.update(q)
    assert validate(L,E)
    return E

def independent_case(L,E,T,W):
    C=independent_classes(L,E)
    ref,n=independent_full(L,E,C,max_nodes=20000)
    ref={frozenset(q) for q in ref}
    for mode in ('matching','direct'):
        A={}; G=list(six(L,E,T,abstract_control=T is None,audit=A,mode=mode))
        assert {normalized(q) for q in G}==ref and len(G)==len(ref)
        if W is not None:assert normalized(W) in ref
        print('exact', 'abstract positive' if T is None else 'KTS negative',L,mode,A,'independent nodes',n)
    if T is not None: assert not ref

def main():
    assert len(list(matchings([list(range((i//3)*3,(i//3)*3+3)) for i in range(9)])))==216
    two=[(i,i^1) if i<6 else (i,6+(i-6+1)%3) for i in range(9)]
    assert len(list(matchings(two)))==16
    print('independent extremal matching fixtures: degree2=16 degree3=216')
    _,_,T,W=realaug()
    EE={edge(a,b) for a,b in combinations(range(117),2) if color(a)!=color(b) and not(set(T[a])&set(T[b]))}
    found=0
    for L,orb in classes():
        p,t,f,l,a,S,j,C=geometry(L)
        print('orbit',L,'size',len(orb),'degrees',[d for _,d,_ in S],'budget',p)
        F=shift_fixture(L)
        if F is not None:
            E,Z,n=F
            print('abstract witness built in',n,'nodes')
            independent_case(L,E,None,Z)
            found+=1
        else:print('synthetic construction cap exhausted without witness (no mathematical inference)')
        E=real_negative(L,EE,T,W)
        independent_case(L,E,T,None)
    assert found>=1
if __name__=="__main__":main()
