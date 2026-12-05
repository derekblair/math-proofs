#!/usr/bin/env python3
"""Bounded exact semantic audit; no cryptographic primitive is instantiated."""
from itertools import combinations, product
from collections import Counter

def xor(a,b):
    return (a&b).bit_count()&1

def closure(n,edges,root):
    found={root}
    while True:
        more=found|{v for u,v in edges if u in found}
        if more==found:return found
        found=more

dag_count=forest_count=protected_pairs=embedding_checks=archive_checks=0
for n in range(1,5):
    all_edges=list(combinations(range(n),2))
    for z in range(1<<len(all_edges)):
        E=[edge for i,edge in enumerate(all_edges) if z>>i&1]
        reach=[closure(n,E,j) for j in range(n)]
        dag_count+=1
        parentes=[[-1]+[p for p,q in E if q==j] for j in range(n)]
        for f in product(*parentes):
            forest_count+=1
            W=[(p,q) for p,q in E if f[q]!=p]
            for h in range(1,1<<n):
                H={j for j in range(n) if h>>j&1}
                A={j for j in range(n) if reach[j]&H}
                protected_pairs+=1
                unfinished=set(A)
                dummy=set()
                for u in sorted(A):
                    for p,q in E:
                        if q==u:
                            assert p in A and p not in unfinished
                    # Model ciphertext plaintext dependency directly. If a
                    # seed is unknown, no surviving plaintext operand is it.
                    assert all(v!=u or (p,v) in dummy for p,v in W)
                    # Both samplers (forest root and hidden independent child
                    # label) must have exactly one intended secret provider.
                    if f[u]<0:
                        assert not any((p,u) in E and f[u]==p for p in range(n))
                    else:
                        assert f[u] in A and f[u] not in unfinished
                    embedding_checks+=1
                    dummy.update((p,q) for p,q in W if p==u)
                    unfinished.remove(u)
                for x in range(1<<n):
                    if any(x>>u&1 for u in A):continue
                    independently=set()
                    stack=[u for u in range(n) if x>>u&1]
                    while stack:
                        u=stack.pop()
                        if u in independently:continue
                        independently.add(u)
                        stack.extend(v for p,v in E if p==u)
                    assert not independently&H
                    assert not independently&A
                    assert all((p,v) not in dummy for p,v in W if p in independently)
                    archive_checks+=1
print("DAGs",dag_count,"forests",forest_count,"protected sets",protected_pairs,
      "seed embeddings",embedding_checks,"legal archive unions",archive_checks)

# For a fixed adaptive leaf, enumerate all hidden assignments using literal
# equations. Independently compute row span by explicitly taking every XOR.
# Conditional outside keys are fixed; outcomes and row choices are arbitrary.
def leaf_counts(hidden, outside, pre, target, post, ap, challenge, bp):
    c0=c1=0
    for U in range(8):
        if U & ~hidden: continue
        key=U|outside
        if xor(key,pre)!=ap or xor(key,post)!=bp:continue
        c0+=1
        c1+=xor(key,target)==challenge
    # Common denominator: random game has c0 / (2 * #hidden); real c1 / #hidden.
    return 2*c1,c0

safe=unsafe=separating=0
for H in range(1,8):
    for outside in range(8):
        if outside&H:continue
        for pre,t,post in product(range(8),range(1,8),range(8)):
            a,b=pre&H,post&H
            rank_good=(t&H) not in {0,a,b,a^b}
            for ap,c,bp in product(range(2),repeat=3):
                real,rand=leaf_counts(H,outside,pre,t,post,ap,c,bp)
                if rank_good:
                    assert real==rand
                    safe+=1
                else:
                    unsafe+=1
                    if real!=rand:separating+=1
print("safe exact transcript leaves",safe,"unsafe leaves",unsafe,"unsafe unequal leaves",separating)
assert safe>0 and separating>0

# Test actual adaptive message tree with both future rows chosen as functions
# of the challenge, and a two-domain first-witness partition.
family=(1,3,7)
def transcript_game(mode, api_bad=False):
    D=Counter()
    for full in range(8):
        for coins in range(2):
            pre=6
            a=xor(full,pre)
            target=(1,3)[a]
            c=xor(full,target) if mode=="real" else coins
            post=(4,2)[c] if not api_bad else (target,2)[c]
            b=xor(full,post)
            E=next((H for H in family if target&H not in {0,pre&H,post&H,(pre^post)&H}),None)
            if E is not None:D[(pre,a,target,c,post,b,E)]+=1
    return D
for test in [False,True]:
    A,B=transcript_game("real",test),transcript_game("random",test)
    assert A and A==B
print("actual adaptive witness-partition games",2)
# Examples separating archive reach from authorized interface knowledge.
assert 0b011==(0b101^0b110)
target=1;other=3
assert target not in {0,other}
assert all(target&H in {0,other&H} for H in (1,2))
print("linear API separation controls",2)

# Brute-force weighted forest optimization across every small DAG. Allow all
# vertices with an incoming edge to choose any one parent independently.
optimization_checks=0
for n in range(1,5):
    all_edges=list(combinations(range(n),2))
    masks=[{i} for i in range(n)]+[set(p) for p in combinations(range(n),2)]
    for z in range(1<<len(all_edges)):
        E=[edge for i,edge in enumerate(all_edges) if z>>i&1]
        H=[{u for u in range(n) if closure(n,E,u)&D} for D in masks]
        weights={u:sum(u in D for D in H) for u in range(n)}
        pre=[[p for p,q in E if q==j] or [-1] for j in range(n)]
        def cost(F):
            W=set(E)-{(u,v) for v,u in enumerate(F) if u>=0}
            return sum(sum(u in D for D in H) for u,v in W)
        good=tuple(max(P,key=lambda u:weights.get(u,0)) for P in pre)
        assert cost(good)==min(map(cost,product(*pre)))
        optimization_checks+=1
print("weighted forest optima checked by direct enumeration",optimization_checks)
