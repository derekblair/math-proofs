from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys

n=int(sys.argv[1]) if len(sys.argv)>1 else 15
pairs=list(combinations(range(n),2))
def edge(a,b):return tuple(sorted((a,b)))
def decode(s):
    assert ord(s[0])-63==n
    a=''.join(f'{ord(c)-63:06b}' for c in s.strip()[1:])
    E={(i,j) for x,(i,j) in zip(a,((i,j) for j in range(n) for i in range(j))) if x=='1'}
    assert len(E)==2*n and 0==int(a[n*(n-1)//2:] or '0',2)
    return E

def adjacency(E):
    A=[set() for _ in range(n)]
    for i,j in E:A[i].add(j);A[j].add(i)
    return A

def factors(E):
    # Choose, all at once, the remaining edges at a most-constrained vertex.
    A=adjacency(E)
    def dfs(A,left,F):
        if not any(left):
            yield frozenset(F)
            return
        if any(len(r)<d for r,d in zip(A,left)):return
        k=min((i for i,d in enumerate(left) if d>0),key=lambda i:(len(A[i])-left[i],i))
        for take in combinations(sorted(A[k]),left[k]):
            B=[x.copy() for x in A];D=left[:]
            for j in B[k]:B[j].remove(k)
            B[k].clear();D[k]=0
            for j in take:D[j]-=1
            for j in take:
                if D[j]==0:
                    for h in B[j]:B[h].remove(j)
                    B[j].clear()
            yield from dfs(B,D,F+[edge(k,j) for j in take])
    yield from dfs(A,[2]*n,[])

def allowed(A,Z):
    # Each right site is an edge of Z in the middle projection.
    # A length-six simple old path means an internal middle two-step
    # path whose projection edges do not use either endpoint owner.
    B=[]
    for i,j in pairs:
        a,b=Z[i],Z[j]
        if set(a)&set(b):continue
        if any(edge(u,w) not in (a,b) and edge(v,w) not in (a,b)
            for u in a for v in b for w in A[u]&A[v]):continue
        B.append((i,j))
    return B

def make(layers):
    G=[[]for _ in range(n*(1+len(layers)))]
    for d,E in enumerate(layers):
        for i,j in E:
            x=d*n+i;y=(d+1)*n+j
            G[x].append(y);G[y].append(x)
    return G

def new_cycle(layers,k):
    A=make(layers);t=(len(layers))*n
    for root in range(t,t+n):
        bucket=defaultdict(list)
        def visit(u,d,seen):
            if d==k//2:
                return True if any(x&seen==(1<<u)|(1<<root) for x in bucket[u]) else (bucket[u].append(seen) or False)
            return any(not seen>>v&1 and (v<t or v>root) and visit(v,d+1,seen|1<<v)
                       for v in A[u])
        if visit(root,0,1<<root):return True
    return False

def short_three(R,Q):
    # R: ordered middle-projection edges from the old interface.
    rows=[[]for _ in range(n)]
    for i,e in enumerate(R):
        for u in e:rows[u].append(i)
    left={edge(*a) for a in rows}
    if Q&left:return 4
    adjm=[0]*n
    for a,b in Q|left:adjm[a]|=1<<b;adjm[b]|=1<<a
    return 8 if any((adjm[a]&adjm[b]).bit_count()>=2 for a,b in pairs) else 0

def last_allowed(layers):
    A=make(layers);off=n*len(layers);F=set()
    for a in range(off,off+n):
        def go(v,d,seen):
            if d in (2,6) and v>=off:F.add(edge(a-off,v-off))
            if d==6:return
            for u in A[v]:
                if not seen>>u&1:go(u,d+1,seen|1<<u)
        go(a,0,1<<a)
    return [e for e in pairs if e not in F]

stats=Counter();factor_counts=[];third=Counter();terminal=Counter();last=Counter();good=[]
for line in Path('seed'+str(n)+'.g6').read_text().splitlines():
    E=decode(line);A=adjacency(E)
    assert all(len(a)==4 for a in A) and all(len(A[a]&A[b])<=1 for a,b in pairs)
    census=0
    for L in factors(E):
        census+=1
        R=sorted(E-L); Left=sorted(L)
        Z=allowed(A,R)
        m=min(map(len,adjacency(Z)));stats[m]+=1
        C=list(factors(Z))
        if C:third[len(C)]+=1
        base=[[(j,v)for j, ab in enumerate(Left) for v in ab],
              [(u,j)for j, ab in enumerate(R) for u in ab]]
        for Q in C:
            fourth=base+[[(v,j)for j,ab in enumerate(sorted(Q)) for v in ab]]
            stop=short_three(R,Q)
            if stop:terminal[stop]+=1
            elif new_cycle(fourth,4):terminal[4]+=1
            elif new_cycle(fourth,8):terminal[8]+=1
            else:
                terminal[0]+=1
                if not good: good.append(fourth)
                P=last_allowed(fourth)
                tail=list(factors(P))
                last[len(tail)]+=1
                for T in tail:
                    fifth=fourth+[[(v,j)for j,ab in enumerate(sorted(T)) for v in ab]]
                    assert new_cycle(fifth,4) or new_cycle(fifth,8),('WITNESS5',fifth)
    factor_counts.append(census)
print('n=',n,'factorisations=',factor_counts,'min allowed degree=',sorted(stats.items()))
print('surviving prefix factor multiplicity=',sorted(third.items()),'terminal cycles=',sorted(terminal.items()),'fifth allowed=',sorted(last.items()))
if good:
    import json
    Path('verified-four-'+str(n)+'.json').write_text(json.dumps(good[0]))
if n==15:
    assert factor_counts==[680,652]
    assert stats=={0:282,1:678,2:372} and third=={1:6,2:68,89:6} and terminal=={8:676}

if n==16: assert len(factor_counts)==1 and sum(factor_counts)==1018 and sum(terminal.values())==103573 and terminal[0]==3 and last=={0:3}
if n==17: assert len(factor_counts)==5 and sum(factor_counts)==7888 and sum(terminal.values())==64548 and terminal[0]==6 and last=={0:6}
