from pathlib import Path
import gzip,json
from chart_forms import cover,R,literal_lift,verify_square,chart_forms,A,E,Tadj,chords
from collections import deque
from itertools import product
def lifted_permutations(v):
    voltage={}
    for (a,b),k in zip(chords,v):
        voltage[a,b]=k
        voltage[b,a]=-k
    for p in A:
        for c in (1,2):
            def diff(a,b):
                return voltage.get((p[a],p[b]),0)-c*voltage.get((a,b),0)
            h={0:0}
            todo=deque([0])
            while todo:
                a=todo.popleft()
                for b in Tadj[a]:
                    if b not in h:
                        h[b]=(h[a]+diff(a,b))%3
                        todo.append(b)
            if not all((h[b]-h[a]-diff(a,b))%3==0 for a,b in E):
                continue
            for t in range(3):
                yield tuple(3*p[a]+(c*s+h[a]+t)%3
                            for a,s in product(range(10),range(3)))

def action_matrices(X, automorphisms):
    tree=[[] for _ in range(30)]
    chords=[None]*16
    for (a,b),(i,s) in X.items():
        if s!=1:
            continue
        if i<0:
            tree[a].append(b)
            tree[b].append(a)
        else:
            chords[i]=(a,b)
    def path(a,b):
        todo=deque([(a,[a],-1)])
        while todo:
            v,p,t=todo.popleft()
            if v==b:
                return p
            for w in tree[v]:
                if w!=t:
                    todo.append((w,p+[w],v))
        raise AssertionError('no tree path')
    result=set()
    for p in automorphisms:
        assert sorted(p)==list(range(30))
        assert {(p[a],p[b]) for a,b in X}==set(X)
        rows=[]
        for a,b in chords:
            # Traverse the chord a -> b, then the tree path b -> a.
            W=[p[u] for u in path(b,a)]
            row=[0]*16
            for x,y in zip(W,W[1:]+W[:1]):
                j,s=X[x,y]
                if j>=0:
                    row[j]=(row[j]+s)%3
            rows.append(tuple(row))
        result.add(tuple(rows))
    return result



D={str(i):json.loads(gzip.decompress(Path(__file__).with_name(f'charts-{i}.json.gz').read_bytes())) for i in (0,5,10,11)}
assert {int(k) for k in D}=={0,5,10,11}
print(len(D))
for i,T in sorted(D.items(),key=lambda p:int(p[0])):
    v0=R[int(i)]
    X=cover(v0)
    data=T['charts']
    holdouts=T['holdouts']
    expected=sorted(int(k)for k in json.loads(Path(__file__).with_name('holdout0.json').read_text())['embeddings'])
    assert holdouts==(expected if i=='0' else [])
    skip=set()
    if holdouts:
        transforms=action_matrices(X,lifted_permutations(v0))
        for code in holdouts:
            w=tuple(code//3**j%3 for j in range(16))
            for M in transforms:
                V=tuple(sum(a*b for a,b in zip(row,w))%3 for row in M)
                for sign in (1,2):
                    skip.add(sum((sign*x%3)*3**j for j,x in enumerate(V)))
    assert not holdouts or set(holdouts)<=skip
    assert 0 not in skip
    print(i,len(data),len(skip))
    print(*sorted(skip))
    for code,cert in data:
        assert 0<code<3**16
        w=tuple(code//3**j%3 for j in range(16))
        verify_square(literal_lift(X,w),cert)
        h,_,_,P,Q=cert
        assert len(P)==len(Q)==h+1
        yes,no=chart_forms(X,cert)
        print(code,len(yes),len(no))
        for r in sorted(yes):
            assert sum(a*b for a,b in zip(r,w))%3==0
            print(*r)
        for r in sorted(no):
            assert sum(a*b for a,b in zip(r,w))%3!=0
            print(*r)
