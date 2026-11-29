"""Four-branch exact linear-extension count, rank and sampling, with no memoization."""
from fractions import Fraction as Q
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
from random import Random
from secrets import randbelow

_spec=spec_from_file_location("paired",Path(__file__).with_name("linear-extensions-paired-volume.py"))
_pair=module_from_spec(_spec);_spec.loader.exec_module(_pair)
_old=_pair._old
Poset,bits=_pair.Poset,_pair.bits

def match(N, linked):
    taken=set();edges=[]
    for i,j in combinations(range(N),2):
        if i not in taken and j not in taken and linked(i,j):
            edges.append((i,j));taken.update((i,j))
    return tuple(edges),set(range(N))-taken

def prepare(P):
    M=_old.maximum_matching(P)
    core=sum(1<<v for e in M for v in e)
    units=M+tuple((v,) for v in bits(P.full^core))
    def related(A,B):
        return any(((P.pred[u]|P.succ[u])>>v)&1 for u in A for v in B)
    pairs,free=match(len(units),lambda i,j:related(units[i],units[j]))
    x=sum(len(units[i])==len(units[j])==2 for i,j in pairs)
    y=len(pairs)-x
    groups=pairs+tuple((i,) for i in sorted(free))
    groups_vertices=[tuple(v for i in m for v in units[i]) for m in groups]
    second,free2=match(len(groups),lambda i,j:related(groups_vertices[i],groups_vertices[j]))
    assert all(len(groups[i])==2 or len(groups[j])==2 for i,j in second)
    deleteB=set(range(len(units)))-free
    deleteC={v for i,j in second for k in (i,j) for v in groups[k]}
    deleteC.update(min(groups[i],key=lambda j:(len(units[j]),j)) for i in free2 if len(groups[i])==2)
    def residual(delete):
        H=sum(1<<v for i in delete for v in units[i])
        C=tuple(c for i,c in enumerate(units) if i not in delete)
        return H,C
    return (len(M),x,y,len(second)), ((core,units[len(M):]),residual(deleteB),residual(deleteC))

def bounds(n,profile):
    m,x,y,s=profile
    return (
      (2**n)*Q(8,3)**m*Q(31,35)**x,
      Q(5,2)**n*Q(24,25)**m*Q(35,36)**x*(Q(29,30)*Q(825,841)*Q(49,48))**y*Q(48,49)**s,
      (2**n)*Q(3,2)**m*Q(64,9)**x*Q(16,3)**y,
      (2**n)*Q(3,2)**m*Q(8,3)**(x+y+2*s),
    )

def count(P, trace=None):
    profile,integrals=prepare(P)
    base=bounds(P.n,profile)
    branch=min(range(4),key=base.__getitem__)
    if trace is not None:trace.append("UABC"[branch])
    if branch==1:return P.exact()
    return _pair.paired_count(P,*integrals[(0,0,1,2)[branch]])

def rank(P,sequence):
    x=tuple(sequence)
    if len(x)!=P.n or set(x)!=set(range(P.n)):raise ValueError("not a permutation")
    S=P.full;ans=0
    for v in x:
        if P.pred[v]&S:raise ValueError("not a linear extension")
        for u in bits(S):
            if u>=v:break
            if not(P.pred[u]&S):ans+=count(_old.induced(P,S^(1<<u)))
        S^=1<<v
    return ans

def unrank(P,k):
    if k<0 or k>=count(P):raise ValueError("rank out of range")
    S=P.full;out=[]
    while S:
        for v in bits(S):
            if P.pred[v]&S:continue
            T=S^(1<<v);w=count(_old.induced(P,T))
            if k<w:out.append(v);S=T;break
            k-=w
    return tuple(out)

def uniform(P):
    return unrank(P,randbelow(count(P)))

def test():
    R=Random(176);branches=[];fixtures=roundtrips=0
    for n in range(8):
        E=list(combinations(range(n),2))
        for mask in (range(1<<len(E)) if n<=5 else (R.randrange(1<<len(E)) for _ in range(75))):
            P=Poset(n,[e for i,e in enumerate(E) if mask>>i&1])
            profile,args=prepare(P)
            want=_old._prev.oracle(P)(P.full)
            for H,C in args:
                assert all(not (((P.pred[u]|P.succ[u])>>v)&1)
                           for j,a in enumerate(C) for b in C[j+1:] for u in a for v in b)
                assert _pair.paired_count(P,H,C)==want
            assert count(P,branches)==want
            fixtures+=1
            if n and R.randrange(17)==0:
                for k in (0,want//2,want-1):
                    assert rank(P,unrank(P,k))==k
                    roundtrips+=1
    P=Poset(9,[(0,2),(1,2),(1,3)])
    profile,args=prepare(P);want=_old._prev.oracle(P)(P.full)
    assert want==75600 and all(_pair.paired_count(P,H,C)==want for H,C in args)
    assert count(P,branches)==want
    fixtures+=1
    assert set(branches)==set("UABC")
    print(fixtures,"oracle fixtures; three forced volume evaluations each;",
          roundtrips,"rank round trips", {s:branches.count(s) for s in "UABC"})
if __name__=="__main__":test()
