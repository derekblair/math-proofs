"""Check exact physical stencil coverage and directly replay all local loads."""
import json,sys
from collections import Counter
from itertools import permutations
from atlas_transport import decode,key,I,auto,bij_to
from exception import rooted, profile
from rank_symmetry import tag_maps
from k4block import extract, literal, key as local_key

def pair(a,b):return tuple(sorted((a,b),key=str))

def tag_tree(root,g,t,p=-1):
    if root in t:return t[root]
    l,r=(v for v in g[root] if v!=p)
    return pair(tag_tree(l,g,t,root),tag_tree(r,g,t,root))

def tuplify(t):
    if isinstance(t[0],int):return tuple(t)
    return tuple(map(tuplify,t))

def map_tree(t,m):
    if isinstance(t[0],int):return tuple(sorted(m[i] for i in t))
    return pair(*(map_tree(v,m) for v in t))

def ordinary_canon(t):
    return min((map_tree(t,p) for p in permutations(range(4))), key=str)

def full(c,n):
    return frozenset(t for t in range(1<<(2*n)) if
                     __import__('functools').reduce(int.__xor__,(t>>(2*j)&3 for j in range(n)))==c)

def rooted_key(T):return min((map_tree(T,p) for p in permutations(range(4))),key=str)

def required(paths):
    A=tag_maps(I[1])
    words={}
    orbit_keys=[]
    n_ord, n_exc=0,0
    for s in open(paths):
        if not s.startswith('TYPE '):continue
        G,T,H=decode(s)
        orbit_keys.append(key(G,T,H,A))
        if H.count(2):
            assert H.count(2)==7 and H.count(0)==10
            n_ord+=1
            r,D,L=extract(G,T,H)
            for a in (0,1):
                M={u:tuple(v-2 for v in (tuple(k for k in range(2,6) if k not in e) if a else e))
                   for u,e in L.items()}
                w=ordinary_canon(tag_tree(r,D,M))
                words.setdefault('K4',set()).add(w)
                # Actual full-load transfer, direct literal recursion.
                assert all(literal(r,D,{u:tuple(2+v for v in e) for u,e in M.items()},c)==full(c,4)
                           for c in (1,2,3))
        else:
            assert H.count(1)==1
            n_exc+=1
            for shape,E in zip(('3','7'),I):
                Q=bij_to(E); P=auto(E)
                for a in A:
                    v=[(u,Q[a[i]]) for u,i in T]
                    w=min({rooted(G,[(u,E[p[i]]) for u,i in v],H) for p in P},key=str)
                    words.setdefault(shape,set()).add(w)
    assert (n_ord, n_exc)==(8,1) and len(set(orbit_keys))==9
    assert len(words['3'])==4 and len(words['7'])==3
    return set(orbit_keys),words

if __name__=='__main__':
    A,S=required(sys.argv[2])
    B,T=required(sys.argv[3])
    assert A==B and S==T
    supplied={}
    for s,n,w,W in json.load(open(sys.argv[1])):
        t=tuplify(w)
        p=ordinary_canon(t) if s=='K4' else t
        supplied.setdefault(s,set()).add(p)
        assert all(profile(t,c)==full(c,n) for c in (1,2,3))
    assert supplied==S
    print('matched eight locked K4 blocks and one all-short atlas orbit independently')
    print('physical stencil quotients',[(s,len(t)) for s,t in sorted(S.items())],
          '; all literal F4 load profiles complete at each of 3 fixed stems')
