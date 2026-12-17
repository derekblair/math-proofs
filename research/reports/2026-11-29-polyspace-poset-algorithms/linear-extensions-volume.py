"""Exact count/rank/unrank of labeled linear extensions in polynomial space."""
from functools import lru_cache
from itertools import combinations, product
from math import factorial, lcm
from pathlib import Path
from random import Random
from secrets import randbelow
import importlib.util

_spec=importlib.util.spec_from_file_location(
    'previous_poset',Path(__file__).with_name('linear-extensions-polyspace.py'))
_prev=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_prev)
Poset,bits=_prev.Poset,_prev.bits


def maximum_matching(P):
    # Edmonds alternating forests with odd blossom contraction in a simple
    # undirected graph. Each augmentation increases cardinality by one.
    n=P.n
    adj=[tuple(bits(P.pred[i]|P.succ[i])) for i in range(n)]
    match=[-1]*n
    def augment(root):
        base=list(range(n)); parent=[-1]*n; used=[False]*n
        used[root]=True; queue=[root]
        def lca(x,y):
            path=set()
            while True:
                x=base[x];path.add(x)
                if match[x]<0:break
                x=parent[match[x]]
            while True:
                y=base[y]
                if y in path:return y
                y=parent[match[y]]
        def mark(x,b,ch,blossom):
            while base[x]!=b:
                z=match[x]
                blossom[base[x]]=blossom[base[z]]=True
                parent[x]=ch
                ch=z;x=parent[z]
        for u in queue:
            for v in adj[u]:
                if base[u]==base[v] or match[u]==v:continue
                if v==root or (match[v]>=0 and parent[match[v]]>=0):
                    b=lca(u,v)
                    blossom=[False]*n
                    mark(u,b,v,blossom);mark(v,b,u,blossom)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i]=b
                            if not used[i]:
                                used[i]=True;queue.append(i)
                elif parent[v]<0:
                    parent[v]=u
                    if match[v]<0:
                        while v>=0:
                            p=parent[v];other=match[p]
                            match[p]=v;match[v]=p;v=other
                        return
                    z=match[v]
                    used[z]=True;queue.append(z)
    for root in range(n):
        if match[root]<0:augment(root)
    return tuple((i,v) for i,v in enumerate(match) if i<v)


def volume_count(P, pairs):
    n=P.n
    Q=sum((1<<u)|(1<<v) for u,v in pairs)
    q=Q.bit_count()
    assert q==2*len(pairs) and all(P.pred[v]>>u&1 for u,v in pairs)
    A=tuple(bits(P.full^Q))
    assert all(not (P.pred[u] & (P.full^Q)) for u in A)
    lo=tuple(P.pred[u]&Q for u in A);hi=tuple(P.succ[u]&Q for u in A)
    D=lcm(*range(1,n+1))
    stat=0

    for opt in product(*(range(2) if a else range(1) for a in lo)):
        def wt(S):
            c=sum(not (a&~S) if flag else bool(b&S) for flag,a,b in zip(opt,lo,hi))
            d=S.bit_count()+c
            assert 1<=d<=n and D%d==0
            return D//d

        def rec(left,right):
            free=right^left;k=free.bit_count()
            if k==0:return 1
            if k==1:return wt(right)
            intact=tuple((u,v) for u,v in pairs if free>>u&1 and free>>v&1)
            single=free
            for u,v in intact:single ^= (1<<u)|(1<<v)
            choices=[(0,1<<u,(1<<u)|(1<<v)) for u,v in intact]
            choices.extend((0,1<<u) for u in bits(single))
            ans=0
            for t in product(*choices):
                z=sum(t)
                if z.bit_count()!=k//2:continue
                I=left|z
                if any(P.pred[u]&Q&~I for u in bits(z)):continue
                ans+=rec(left,I)*rec(I,right)
            return ans

        part=rec(0,Q)
        stat+=-part if sum(opt)&1 else part
    answer,rem=divmod(stat*factorial(n),D**q)
    assert rem==0 and answer>0
    return answer


def exact_count(P):
    pairs=maximum_matching(P)
    return volume_count(P,pairs) if 23*len(pairs)<=5*P.n else P.exact()


def induced(P,S):
    V=tuple(bits(S));ix={v:i for i,v in enumerate(V)}
    return Poset(len(V),[(ix[u],ix[v]) for v in V for u in bits(P.pred[v]&S)])


def unrank(P,r):
    if r<0 or r>=exact_count(P):raise ValueError('rank is outside the extension list')
    S=P.full;out=[]
    while S:
        for u in bits(S):
            if P.pred[u]&S:continue
            R=S^(1<<u);w=exact_count(induced(P,R))
            if r<w:
                out.append(u);S=R;break
            r-=w
    return tuple(out)


def rank(P,sequence):
    x=tuple(sequence)
    if len(x)!=P.n or set(x)!=set(range(P.n)):raise ValueError('not a permutation')
    S=P.full;r=0
    for v in x:
        if P.pred[v]&S:raise ValueError('not a linear extension')
        for u in bits(S):
            if u>=v:break
            if not P.pred[u]&S:r+=exact_count(induced(P,S^(1<<u)))
        S^=1<<v
    return r


def uniform(P):
    # Exact rejection sampling of a uniform finite rank, with expected
    # polynomial random-bit overhead; no claim of bounded worst-case bits.
    return unrank(P,randbelow(exact_count(P)))


def test():
    rng=Random(72)
    solved=matchtests=orders=0
    for n in range(8):
        all_e=tuple(combinations(range(n),2))
        states=range(1<<len(all_e)) if n<=5 else [rng.randrange(1<<len(all_e)) for _ in range(75)]
        for z in states:
            P=Poset(n,[e for i,e in enumerate(all_e) if z>>i&1])
            M=maximum_matching(P)
            assert len(set(v for pair in M for v in pair))==2*len(M)
            @lru_cache(None)
            def literal_matching(S):
                if not S:return 0
                u=next(bits(S));R=S^(1<<u)
                return max([literal_matching(R)]+[
                    1+literal_matching(R^(1<<v)) for v in bits(R&(P.pred[u]|P.succ[u]))])
            assert len(M)==literal_matching(P.full);matchtests+=1
            want=_prev.oracle(P)(P.full)
            assert volume_count(P,M)==want and exact_count(P)==want;solved+=1
            if n>0 and rng.randrange(13)==0:
                for t in (0,want//2,want-1):
                    assert rank(P,unrank(P,t))==t
                    orders+=1
    print(solved,'exact count comparisons;',matchtests,'literal matching comparisons;',
          orders,'exact rank/unrank round trips')


if __name__=='__main__':test()
