"""Literal weighted and ordinary binary NFAs for a lower-ambiguity hierarchy."""
from collections import defaultdict,Counter
from itertools import product
from random import Random

def parse(word,r):
    """Disjoint recursive parse, independent of the NFA."""
    if not word:return None
    if r==1:return [len(word)] if all(x==1 for x in word) else None
    if word[-1]!=r:return None
    out=[];j=0;k=0
    for i,x in enumerate(word):
        if x==r:
            Q=parse(word[j:i],r-1)
            if Q is None:return None
            out.extend(Q);j=i+1;k+=1
    return [k]+out

def nfa(r):
    # Modes 0=unselected, 1=within selected node of level j,
    # 2=after its end. p is the previous token, 0 only at the start.
    start=(0,0,0)
    S=[(i,j,p) for i in (0,1,2) for j in (range(1,r+1) if i==1 else (0,))
       for p in range(r+1)]
    F={s for s in S if s[0] and s[2]==r}
    E={}
    for s in S:
        i,j,p=s
        for c in range(1,r+1):
            A=[]
            if c!=1 and p!=c-1:continue
            if i==0:
                A.append(((0,0,c),1))
                if c==1:
                    A.extend(((1,j,c),1+(j==1)) for j in range(1,r+1)
                             if p==0 or p>j)
            elif i==1:
                A.append(((2,0,c),1) if c>j else ((1,j,c),1+(c==j)))
            else:A.append(((2,0,c),1))
            E[s,c]=tuple(A)
    return start,F,E

def code(c):return (1,)*(c-1)+(0,)
def encode(W):return tuple(t for c in W for t in code(c))

def binary_nfa(core):
    s,F,E=core;T=defaultdict(set)
    for (a,c),targets in E.items():
        key=code(c)
        for j in (0,1):
            u=('clone',a,j)
            for k,b in enumerate(key):
                if k+1<len(key):
                    v=('prefix',a,j,key[:k+1])
                    T[u,b].add(v);u=v
                else:
                    for b,w in targets:
                        for z in range(w):T[u,key[-1]].add(('clone',b,z))
    return ('clone',s,0),{('clone',s,j) for s in F for j in (0,1)},{
       k:tuple((u,1) for u in A) for k,A in T.items()}

def count(core,word):
    s,F,E=core;A={s:1}
    for c in word:
        B=Counter()
        for u,n in A.items():
            for v,w in E.get((u,c),()):B[v]+=w*n
        A=B
    return sum(n for u,n in A.items() if u in F)

def make_balanced(n,r,k):
    """Produce a word of exact binary length n if there is room."""
    leaves=k**(r-1)
    overhead=sum(j*k**(r-j+1) for j in range(2,r+1))
    if n-overhead<leaves:return None
    q,y=divmod(n-overhead,leaves)
    sizes=iter(q+(i<y) for i in range(leaves))
    def go(j):
        if j==1:return [1]*next(sizes)
        return [c for _ in range(k) for c in go(j-1)+[j]]
    return go(r)

def main():
    rng=Random(4817);checks=0;long=0;invalid=0
    for r in range(1,6):
        A=nfa(r);B=binary_nfa(A)
        for m in range(8):
            for W in product(range(1,min(r,3)+1),repeat=m):
                Q=parse(W,r)
                z=0 if Q is None else sum(1<<x for x in Q)
                assert count(A,W)==count(B,encode(W))==z
                checks+=1
        for _ in range(150):
            n=rng.randrange(1,1900);k=rng.randrange(1,8)
            W=make_balanced(n,r,k)
            if W is None:continue
            w=encode(W);Q=parse(W,r)
            assert len(w)==n and Q
            assert n<= (max(Q)+r)**r
            assert count(B,w)==sum(1<<x for x in Q)
            assert count(B,w+(1,))==0
            long+=1
        for _ in range(300):
            w=tuple(rng.randrange(2) for _ in range(rng.randrange(40)))
            q=[];c=1
            for b in w:
                if b:c+=1
                else:q.append(c);c=1
            Q=None if c!=1 or any(x>r for x in q) else parse(q,r)
            assert count(B,w)==(0 if Q is None else sum(1<<x for x in Q))
            invalid+=1
    print(checks,'exact weighted and binary literal words;',
          long,'exact chosen binary lengths;',invalid,'arbitrary binary words')
if __name__=='__main__':main()
