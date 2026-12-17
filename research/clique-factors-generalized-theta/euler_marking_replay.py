#!/usr/bin/env python3
"""Independent exhaustive oracle for the Euler-tour marking criterion."""
from collections import defaultdict
from itertools import combinations, product
from random import Random
from replay import verify as verify_theta

def build(visits, lengths):
    word=[]; marks=[]
    for i, v in enumerate(visits):
        if v==visits[(i+1)%len(visits)]:
            raise ValueError("loopless core")
        marks.append(len(word))
        word.append((0,v))
        word.extend((1,(i,j)) for j in range(lengths[i]))
    return word,marks

def pair_constraints(visits, word, marks, r):
    negative=[(i,j) for i,j in combinations(range(len(marks)),2) if visits[i]==visits[j]]
    positive=[(i,j) for i,j in combinations(range(len(marks)),2)
              if min(marks[j]-marks[i]-1,len(word)-marks[j]+marks[i]-1)<r-1]
    return negative,positive

def solve_2cnf(n,neg,pos):
    # Literal 2i means visit i is kept; 2i+1 its complement.
    G=[[] for _ in range(2*n)]; R=[[] for _ in G]
    def edge(a,b):
        G[a].append(b); R[b].append(a)
    for cl,offset in ((neg,1),(pos,0)):
        for i,j in cl:
            a,b=2*i+offset,2*j+offset
            edge(a^1,b); edge(b^1,a)
    seen=set(); order=[]
    def post(a):
        if a in seen:return
        seen.add(a)
        for b in G[a]:post(b)
        order.append(a)
    for a in range(2*n):post(a)
    comp={}
    def mark(a,c):
        if a in comp:return
        comp[a]=c
        for b in R[a]:mark(b,c)
    for i,a in enumerate(reversed(order)):mark(a,i)
    if any(comp[2*i]==comp[2*i+1] for i in range(n)):return None
    return {i for i in range(n) if comp[2*i]>comp[2*i+1]}

def gaps_ok(word,marks,S,r):
    omit=[m for i,m in enumerate(marks) if i not in S]
    if len(omit)<2:return True
    return all((b-a-1)%len(word)>=r-1 for a,b in zip(omit,omit[1:]+omit[:1]))

def confirm_parts(word,marks,S,parts,rotate):
    ghosts={m for i,m in enumerate(marks) if i not in S}
    sequence=[u for i,u in enumerate(word) if i not in ghosts]
    assert len(sequence)==len(set(word))==sum(parts)
    sequence=sequence[rotate:]+sequence[:rotate]
    adj=defaultdict(set)
    for a,b in zip(word,word[1:]+word[:1]):
        adj[a].add(b); adj[b].add(a)
    def connected(B):
        todo=[next(iter(B))]; seen=set(todo)
        while todo:
            step=(adj[todo.pop()]&B)-seen
            todo.extend(step); seen.update(step)
        return seen==B
    i=0
    for s in parts:
        B=set(sequence[i:i+s]); i+=s
        assert connected(B) or any(connected(B|{u}) for u in adj if u[0]==0 and u not in B)

def check(visits,lengths,r,rng):
    word,marks=build(visits,lengths)
    positions=defaultdict(list)
    for i,v in enumerate(visits):positions[v].append(i)
    neg,pos=pair_constraints(visits,word,marks,r)
    expected=False
    for tup in product(*positions.values()):
        S=set(tup)
        result=gaps_ok(word,marks,S,r)
        assert result==all(i in S or j in S for i,j in pos)
        expected |= result
    assignment=solve_2cnf(len(visits),neg,pos)
    assert (assignment is not None)==expected
    if assignment is None:return False
    assert all(i not in assignment or j not in assignment for i,j in neg)
    assert all(i in assignment or j in assignment for i,j in pos)
    for V in positions.values():
        if not any(i in assignment for i in V):assignment.add(V[0])
    assert gaps_ok(word,marks,assignment,r)
    total=len(set(word))
    for _ in range(6):
        rem=total; parts=[]
        while rem:
            take=rng.randint(1,min(r,rem));parts.append(take);rem-=take
        confirm_parts(word,marks,assignment,parts,rng.randrange(total))
    return True

if __name__=='__main__':
    rng=Random(523090)
    assert not check([0,1,0,1],[1,1,1,1],4,rng)
    verify_theta([1,1,1,1],[4,2])
    trials=positive=0
    for visits in ([0,1,0,1],[0,1,2,0,1,2],[0,1,2,0,3,4],[0,1,2,1,3,2], [0,1,2,3,0,2,1,3]):
        for _ in range(1200):
            lengths=[rng.randrange(1,10) for _ in visits]
            r=rng.randint(1,12)
            positive+=check(visits,lengths,r,rng)
            trials+=1
    print(f'{trials} exact marking oracles; {positive} satisfiable; {6*positive} literal partitions; scope counter-control passed')
