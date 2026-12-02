#!/usr/bin/env python3
"""Small exact cycle arithmetic controls; none assert global minimality."""
from itertools import combinations, product
from collections import defaultdict

def add(G,a,b):
    if a!=b:G[a].add(b);G[b].add(a)

def copies(G):return {u:set(vs) for u,vs in G.items()}

def walk_add(G,L):
    for a,b in zip(L,L[1:]):add(G,a,b)

def cycles(G):
    idx={v:i for i,v in enumerate(G)}
    out=[]
    for a in G:
        def go(P,S):
            if len(P)>=3 and a in G[P[-1]] and idx[P[1]]<idx[P[-1]]:
                out.append(P)
            for b in G[P[-1]]-S:
                if idx[b]>idx[a]:go(P+[b],S|{b})
        go([a],{a})
    return out

def paths(G,a,b):
    def go(P,S):
        if P[-1]==b:return [P]
        return [Q for x in G[P[-1]]-S for Q in go(P+[x],S|{x})]
    return go([a],{a})

def lo(G):return {len(P) for P in cycles(G)}

def mk(edges):
    G=defaultdict(set)
    for a,b in edges:add(G,a,b)
    return G

def remove(G,a):
    return {v:V-{a} for v,V in G.items() if v!=a}

def quotient(G,u,v):
    im={x:(u if x==v else x) for x in G}
    Q=defaultdict(set)
    for a in G:Q[im[a]]
    for a,B in G.items():
        for b in B:add(Q,im[a],im[b])
    return Q,im

def long(a,b,l,i):
    return [a]+[(i,j) for j in range(1,l)]+[b]

def socket_cases():
    checked=0
    for r,s in product(range(3,7),repeat=2):
        H=defaultdict(set)
        for i,l in enumerate((r,s)):
            walk_add(H,long('a','b',l,i))
        assert len(H['a'])==len(H['b'])==2 and not H['a']&H['b']
        for a,b in [('a','b'),('b','a')]:
            J=remove(H,a)
            for x in H[a]:
                assert x not in H[b]
                P=paths(J,x,b)
                assert P and all(p[0]==x and p[-1]==b for p in P)
                assert all([a]+p in paths(H,a,b) for p in P)
                E=defaultdict(set,copies(J));add(E,x,b)
                assert lo(E)==lo(J)|{len(p) for p in P}
                Q,im=quotient(J,x,b)
                all_q=lo(Q)
                old={len(p) for p in cycles(J) if len(set(map(im.get,p)))==len(p)}
                forced={len(p)-1 for p in P if len(p)>=4}
                assert all_q==old|forced
                # Offsets: x-to-b path edges k closes with k+1 in E and with k in Q;
                # a-x adds 1, so only Q yields terminal length 1 more than its cycle.
                for p in P:
                    assert len([a]+p)-1==len(p)
                    if len(p)>=4:
                        assert len(p)-1 in all_q and len(p) in lo(E)
                checked+=1
    print(f'{checked} asymmetric moves: exact cap, identity, and prefix offsets')

def subdivide(G,a,b,r):
    G[a].remove(b);G[b].remove(a);add(G,a,r);add(G,b,r)

def rooted_controls():
    K=mk(combinations(range(4),2))
    subdivide(K,0,1,'r')
    P=mk([(i,(i+1)%3) for i in range(3)]+[(i+3,((i+1)%3)+3) for i in range(3)]+[(i,i+3) for i in range(3)])
    subdivide(P,0,3,'r')
    checked=dup=0
    for A,B in product((K,P),repeat=2):
        for u,v in product(set(A)-{'r'},set(B)-{'r'}):
            new=defaultdict(set)
            for i,(G,x) in enumerate(((A,u),(B,v))):
                def im(z):
                    return ('shared','root') if z=='r' else ('shared','mark') if z==x else (i,z)
                for a in G:
                    for b in G[a]:add(new,im(a),im(b))
            both = u in A['r'] and v in B['r']
            assert len(new)==len(A)+len(B)-2
            assert len(new['shared','root'])==(3 if both else 4)
            assert len(new['shared','mark'])==(5 if both else 6)
            assert all(len(ns)>=3 for ns in new.values())
            # Exactly one formal length-2 crossing when both short paths exist.
            form=[len(p)+len(q)-2 for p in paths(A,'r',u) for q in paths(B,'r',v)]
            assert form.count(2)==int(both)
            assert lo(new)==lo(A)|lo(B)|{i for i in form if i>=3}
            dup+=both
            checked+=1
    print(f'{checked} arbitrary marked rooted gluings, {dup} explicit two-edge collapses excluded')

if __name__=='__main__':
    socket_cases()
    rooted_controls()
