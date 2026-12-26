#!/usr/bin/env python3
"""Construct and independently check nearly connected partitions of theta graphs."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from random import Random

def construct(lengths, sizes):
    """Path i's interiors are indexed 1..lengths[i] from pole U to pole V."""
    U, V = (-1, 0), (-1, 1)
    active = {i: [(i,j) for j in range(1,l+1)] for i,l in enumerate(lengths)}
    sizes = sorted(sizes, reverse=True)
    r, *sizes = sizes
    chosen = min(active,key=lambda i: len(active[i]))
    fixed, tail = [], []
    if len(active[chosen]) <= r-2:
        block = [U,V] + active.pop(chosen)
        for i in list(active):
            if len(block) == r: break
            seq=active.pop(i)
            take=min(len(seq),r-len(block))
            block += seq[:take]
            tail = seq[take:]
        assert len(block)==r
        fixed.append(block)
    else:
        seq = active.pop(chosen)
        fixed.append([U] + seq[:r-1])
        tail = seq[r-1:] + [V]
    # Assign whole early tail chunks to the largest remaining part when needed.
    offset=0
    while sizes and len(tail)-offset > sizes[0]:
        width=sizes.pop(0)
        fixed.append(tail[offset:offset+width])
        offset+=width
    tail=tail[offset:]
    if not sizes:
        assert not tail and not any(active.values())
        return fixed
    # Take the largest remaining bin last, so the one-sided tail fits unsplit.
    sizes=sizes[1:]+sizes[:1]
    slots=[(i,j) for i, seq in active.items() for j in range(len(seq))]
    slots += [(-2,j) for j in range(len(tail))]
    assert len(slots) == sum(sizes)
    bins=[]; offset=0; mixed={}
    for width in sizes:
        block=slots[offset:offset+width]
        offset+=width
        idx=len(bins)
        bins.append(block)
        if len({i for i,j in block})>1:
            mixed[idx]=len(mixed)%2
    if len(bins)-1 in mixed and mixed[len(bins)-1]!=1:
        mixed={i:1-c for i,c in mixed.items()}
    hits=defaultdict(list)
    for bi,block in enumerate(bins):
        if bi in mixed:
            for i,j in block:
                if i>=0: hits[i].append((bi,j))
    reverse={}
    for i, seq in active.items():
        ends=hits[i]
        if ends and ends[0][1]!=0:
            reverse[i] = mixed[ends[-1][0]]==0
        elif ends and ends[-1][1] != len(seq)-1:
            reverse[i] = mixed[ends[0][0]]==1
        elif ends and ends[0][0]!=ends[-1][0]:
            assert mixed[ends[0][0]] != mixed[ends[-1][0]]
            reverse[i] = mixed[ends[0][0]]==1
        else:
            reverse[i]=False
    return fixed + [[
        tail[j] if i==-2 else active[i][len(active[i])-1-j if reverse[i] else j]
        for i,j in block] for block in bins]

def verify(lengths,sizes):
    U,V=(-1,0),(-1,1)
    edges=set()
    for i,l in enumerate(lengths):
        path=[U]+[(i,j) for j in range(1,l+1)]+[V]
        for a,b in zip(path,path[1:]):
            edges.add((a,b))
    graph=defaultdict(set)
    for a,b in edges:
        graph[a].add(b); graph[b].add(a)
    blocks=construct(lengths,sizes)
    assert sorted(map(len,blocks))==sorted(sizes), (lengths,sizes,blocks)
    assert Counter(x for block in blocks for x in block)==dict.fromkeys(graph,1)
    def connected(S):
        todo=[next(iter(S))]; seen=set(todo)
        while todo:
            new=(graph[todo.pop()]&S)-seen
            todo.extend(new); seen.update(new)
        return seen==S
    for block in blocks:
        S=set(block)
        assert any(connected(S|extra) for extra in (set(),{U},{V})), (lengths,sizes,S)

def integer_partitions(n,hi=None):
    if n==0:
        yield ()
        return
    for k in range(min(n,hi or n),0,-1):
        for tail in integer_partitions(n-k,k):
            yield (k,)+tail

if __name__=='__main__':
    exhaustive=0
    for h in range(2,7):
        for L in combinations_with_replacement(range(8),h):
            if L.count(0)>1 or sum(L)>17: continue
            for P in integer_partitions(2+sum(L)):
                verify(L,P)
                exhaustive+=1
    rng=Random(4327212)
    for _ in range(3000):
        L=tuple(rng.randrange(1,25) for _ in range(rng.randint(2,24)))
        n=sum(L)+2
        cuts=[0]+sorted(rng.sample(range(1,n),rng.randrange(min(n,50))))+[n]
        P=[b-a for a,b in zip(cuts,cuts[1:])]
        verify(L,P)
    print(f'exhaustive={exhaustive}; randomized=3000; all literal tree witnesses valid')
