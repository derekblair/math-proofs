#!/usr/bin/env python3
"""Linear-size 2-CNF for the circular tour marking criterion."""

class Formula:
    def __init__(self, n):
        self.n = n
        self.pairs = []

    def new(self):
        x = 2*self.n
        self.n += 1
        return x

    def either(self, a, b):
        self.pairs.append((a, b))

    def solve(self):
        G = [[] for _ in range(2*self.n)]
        R = [[] for _ in G]
        for a,b in self.pairs:
            G[a^1].append(b)
            G[b^1].append(a)
            R[b].append(a^1)
            R[a].append(b^1)
        gray = bytearray(len(G))
        order = []
        for start in range(len(G)):
            if gray[start]: continue
            stack = [start]
            while stack:
                a = stack.pop()
                if a < 0:
                    order.append(~a)
                elif not gray[a]:
                    gray[a] = 1
                    stack.append(~a)
                    stack.extend(b for b in G[a] if not gray[b])
        comp = [-1]*len(G)
        for index,start in enumerate(reversed(order)):
            if comp[start]>=0: continue
            comp[start] = index
            stack = [start]
            while stack:
                for b in R[stack.pop()]:
                    if comp[b]<0:
                        comp[b] = index
                        stack.append(b)
        if any(comp[i]==comp[i^1] for i in range(0,len(G),2)):return None
        out = [comp[i] > comp[i^1] for i in range(len(G))]
        assert all(out[a] or out[b] for a,b in self.pairs)
        return out

def encode(visits, marks, circumference, r):
    t = len(visits)
    F = Formula(t)
    previous = {}
    for i,v in enumerate(visits):
        x = 2*i
        old = previous.get(v)
        if old is None:
            previous[v] = x
        else:
            q = F.new()
            F.either(old^1, x^1)  # Previous true forbids this selection.
            F.either(old^1, q)
            F.either(x^1, q)
            previous[v] = q
    front, back = [], []
    def push(stack, index):
        q = F.new()
        F.either(q^1, 2*(index%t))
        if stack: F.either(q^1, stack[-1][1])
        stack.append((index,q))
    def expire(i):
        if not front and back:
            while back:
                push(front,back.pop()[0])
        if front and front[-1][0] == i: front.pop()
    unfolded = marks+[x+circumference for x in marks]
    j=0
    for i,m in enumerate(marks):
        expire(i)
        j=max(j,i+1)
        while j<i+t and unfolded[j]-m<r:
            push(back,j)
            j+=1
        for stack in (front,back):
            if stack: F.either(2*i,stack[-1][1])
    return F

def select(F, visits):
    truth=F.solve()
    if truth is None:return None
    answer={i for i,_ in enumerate(visits) if truth[2*i]}
    chosen={v for i,v in enumerate(visits) if i in answer}
    for i,v in enumerate(visits):
        if v not in chosen:
            chosen.add(v)
            answer.add(i)
    return answer

if __name__ == "__main__":
    from euler_marking_replay import build,pair_constraints,solve_2cnf,gaps_ok,confirm_parts
    from random import Random
    rng=Random(223492)
    checks=sat=0
    for _ in range(15000):
        t=rng.randint(2,30)
        visits=[rng.randrange(rng.randint(3,12))]
        for i in range(1,t):
            options=[x for x in range(6) if x!=visits[-1] and (i<t-1 or x!=visits[0])]
            visits.append(rng.choice(options))
        lengths=[rng.randrange(1,7) for _ in visits]
        word,marks=build(visits,lengths)
        r=rng.randint(1,len(word)+4)
        neg,pos=pair_constraints(visits,word,marks,r)
        literal=solve_2cnf(t,neg,pos)
        reduced=encode(visits,marks,len(word),r)
        S=select(reduced,visits)
        assert (S is not None)==(literal is not None)
        if S is not None:
            assert len(S)==len({visits[i] for i in S})==len(set(visits))
            assert gaps_ok(word,marks,S,r)
            n=len(set(word)); q,s=divmod(n,r)
            confirm_parts(word,marks,S,[r]*q+([s] if s else []),rng.randrange(n))
            sat += 1
        assert reduced.n <= 6*t and len(reduced.pairs) <= 13*t
        checks += 1
    print(f"{checks} explicit 2-CNF comparison fixtures, {sat} literal partition replays")
    # Both the same-label and near-position quadratic clause families are dense.
    t=120000
    vs=[i%2 for i in range(t)]
    F=encode(vs,list(range(0,2*t,2)),2*t,t)
    assert F.n<=6*t and len(F.pairs)<=13*t and select(F,vs) is None
    print(f"Dense stress: {t} visits, {F.n} variables, {len(F.pairs)} clauses")
