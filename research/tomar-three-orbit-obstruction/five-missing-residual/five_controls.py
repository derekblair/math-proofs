from collections import Counter
from itertools import combinations
from controls import independent_classes,independent_full,normalized,realaug
from five import binary_covers,center_and_pair,five
from pencil import covers,is_pencil
from residual import OFF,blocks,byLine,color,comps,edge,fixture,r,validate

def mask_census():
    D=Counter()
    N=0
    for L in combinations(range(13),5):
        profile=tuple(sorted(len(comps(L,l)[0]) for l in L))
        if any(is_pencil(S) for S in combinations(L,4)):
            assert profile==(1,1,1,1,9)
        else:
            O,l,m=center_and_pair(L)
            F=set(OFF[l]-OFF[m])|{O}
            assert len(F)==4
            assert all(r(L,O,c)==1 for c in F-{O})
            assert all(r(L,O,c)==2 for c in OFF[l]-F)
            for k in L:
                for C in comps(L,k):
                    if len(C)==4:
                        N+=1
                        assert [min(r(L,a,b) for b in C) for a in OFF[k]-set(C)]==[2]*5
        D[profile]+=1
    assert D=={(1,1,1,1,9):117,(2,4,4,4,4):702,(2,2,2,4,4):468} and N==3744
    print('1287 masks; exact profile census',sorted(D.items()),'four-components checked',N)

def switches():
    need=set(range(81)); anchors=set(range(9))
    rows=[tuple(i+9*c for c in range(9)) for i in range(9)]
    # Four independent two-cycles, 16 covers. This is a combinatorial row fixture, not a KTS.
    for i in range(8):
        rows.append(tuple([i,*[(i^1)+9*c for c in range(1,9)]]))
    A={}
    X=list(binary_covers(rows,need,anchors,A))
    Y=list(covers(rows,need))
    eq=lambda cs:{frozenset(c) for c in cs}
    assert len(X)==16 and A['optional_sccs']==4 and eq(X)==eq(Y)
    # One toggle now uses a donor in another SCC (or collides with same row's other block);
    # condition after inter-SCC dependency removal must still be exact.
    rows[-1]=rows[-1][:-1]+(72+8,)
    A={}; X=list(binary_covers(rows,need,anchors,A));Y=list(covers(rows,need))
    assert len(X)==8 and A['optional_sccs']==3 and eq(X)==eq(Y)
    print('pure exact-cover controls: 16 independent SCC covers; one forbidden dependency leaves 8')

def planted():
    for L in ((0,1,2,4,5),(0,1,2,4,9)):
        E,W=fixture(L); A={}
        G=list(five(L,E,None,abstract_control=True,audit=A))
        I=independent_classes(L,E)
        H,n=independent_full(L,E,I)
        assert {normalized(t) for t in G}=={frozenset(q) for q in H} and normalized(W) in map(normalized,G)
        print('abstract positive mask',L,A,'per-line candidate counts',[len(v) for v in I.values()], 'independent nodes',n)

def abstract_five_pencil():
    from controls import synthetic,plus
    Pi,E,W,_=synthetic()
    l=next(i for i in range(13) if i not in Pi)
    cs=sorted(OFF[l]); group={}
    def visit(i):
        if i==9:return True
        c=cs[i]
        for h in range(9):
            if any(edge(9*c+plus(z,h),9*d+plus(z,v)) in E
                   for d,v in group.items() for z in range(9)): continue
            group[c]=h
            if visit(i+1):return True
            del group[c]
        return False
    assert visit(0)
    W[l]=list(tuple(9*c+plus(z,group[c]) for c in cs) for z in range(9))
    E=byLine(W.values()); L=tuple(sorted((*Pi,l)))
    assert validate(L,E)
    I=independent_classes(L,E); H,n=independent_full(L,E,I)
    A={}; G=list(five(L,E,None,abstract_control=True,audit=A))
    assert {normalized(t) for t in G}=={frozenset(q) for q in H} and normalized(W) in map(normalized,G)
    print('abstract positive pencil-plus-one',L,A,'per-line candidate counts',[len(w) for w in I.values()], 'independent nodes',n)

def real_negative():
    _,_,T,W=realaug()
    center=next(c for c in range(13) if all(c not in OFF[l] for l in W))
    EE={edge(a,b) for a,b in combinations(range(117),2) if color(a)!=color(b) and not(set(T[a])&set(T[b]))}
    # Extend planted line classes to selected exact per-color-pair degrees.
    def extend(L,allw):
        E={edge(a,b) for C in allw.values() for row in C for a,b in combinations(row,2)}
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
                opts=[b for b in B if right[b] and edge(a,b) in EE-E]
                for G in combinations(opts,left[a]):
                    for b in G:right[b]-=1
                    w=rec(tail)
                    for b in G:right[b]+=1
                    if w is not None:return tuple(edge(a,b) for b in G)+w
                return None
            w=rec([a for a in A if left[a]])
            if w is None:return None
            E.update(w)
        assert validate(L,E)
        return E
    I=independent_classes(range(13),EE)
    psol={k:next(covers(I[k],{b for c in OFF[k] for b in blocks(c)}),None) for k in I}
    assert sorted(k for k in I if I[k])==[0,1,2,3]
    categories={}
    for l,m in combinations((k for k in range(13) if k not in W),2):
        L=tuple(sorted((*W,l,m)))
        key=tuple(sorted(len(comps(L,k)[0]) for k in L))
        if key in categories:continue
        planted=dict(W)
        planted.update({k:psol[k] for k in (l,m) if psol[k] is not None})
        E=extend(L,planted)
        if E is None: continue
        I=independent_classes(L,E)
        assert all(set(C)<=set(I[k]) for k,C in planted.items())
        H,n=independent_full(L,E,I)
        if H:continue
        A={}; G=list(five(L,E,T,audit=A))
        assert not G
        categories[key]=L
        print('genuine KTS degree-valid augmented negative',L,A,
               'per-line candidate counts',[len(v) for v in I.values()],'independent nodes',n)
    assert categories.keys()=={(1,1,1,1,9),(2,4,4,4,4),(2,2,2,4,4)},categories

def run():
    mask_census()
    switches()
    planted()
    abstract_five_pencil()
    real_negative()

if __name__=="__main__":run()
