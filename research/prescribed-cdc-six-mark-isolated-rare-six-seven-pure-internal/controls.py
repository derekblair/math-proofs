"""Independent optional/mandatory orientation and literal palette controls."""
from itertools import product
from functools import cache
from collections import Counter
import heapq
from port_gate import owner_plan,line_graph_check

def families(n):
    """All labelled trees via a Prüfer inverse, truncated at cubic degree."""
    for P in product(range(n),repeat=n-2):
        deg=[1+P.count(i) for i in range(n)]
        if max(deg)>3:continue
        A=[i for i,j in enumerate(deg) if j==1]
        heapq.heapify(A)
        E=[]
        for w in P:
            u=heapq.heappop(A)
            E.append((u,w))
            deg[w]-=1
            if deg[w]==1:heapq.heappush(A,w)
        E.append(tuple(A))
        yield E

def verify_plan(E,R,W,triples):
    assert R<=W.keys()<=set(range(len(E)))
    assert all(v in E[i] for i,v in W.items())
    C=Counter(W.values())
    assert all(s==2 or (triples and s==3) for s in C.values())

def brute(E,R,triples):
    choices=[tuple(e) if i in R else (*e,None) for i,e in enumerate(E)]
    for V in product(*choices):
        C=Counter(v for v in V if v is not None)
        if all(s==2 or (triples and s==3) for s in C.values()):return True
    return False

def perfect(n,E):
    adj={v:set() for v in range(n)}
    for a,b in E:adj[a].add(b);adj[b].add(a)
    @cache
    def f(S):
        if not S:return True
        i=min(S)
        return any(f(S-{i,j}) for j in adj[i]&S)
    return f(frozenset(range(n)))

def tests():
    caps=pairs=all_mandatory=0
    for n in range(2,8):
        for E in families(n):
            R=set(range(len(E)))
            W=owner_plan(E,R)
            assert (W is not None) != perfect(n,E)
            if W is not None:verify_plan(E,R,W,True)
            all_mandatory+=1
            if n<=6:
                for x in range(1<<len(E)):
                    R={i for i in range(len(E)) if x>>i&1}
                    W=owner_plan(E,R)
                    assert (W is not None)==brute(E,R,True)
                    if W is not None:verify_plan(E,R,W,True)
                    W=owner_plan(E,R,False)
                    assert (W is not None)==line_graph_check(E,R)
                    if W is not None:verify_plan(E,R,W,False)
                    caps+=1;pairs+=1
    print('exact optional triple recurrence / brute orientations',caps)
    print('exact optional pair recurrence / independent line-graph matchings',pairs)
    print('all-mandatory perfect-matching characterization over cubic trees',all_mandatory)

if __name__=='__main__':tests()
