"""Choose disjoint 2/3-port permutation groups on a rare shaft forest."""
from itertools import product

def owner_plan(edges, required, triples=True):
    """Map chosen edge index to its owner endpoint, or return None.

    A required shaft must be chosen. Optional long ones may be unselected.
    Owner degrees are 0,2,3 (or only 0,2 in pair mode).
    """
    adj={}
    for i,(a,b) in enumerate(edges):
        adj.setdefault(a,[]).append((b,i))
        adj.setdefault(b,[]).append((a,i))
    assert all(len(L)<=3 for L in adj.values())
    required=frozenset(required)
    degrees={0,2,3} if triples else {0,2}
    seen=set()
    ways={}
    def visit(v,p):
        assert v not in seen
        seen.add(v)
        ch=[(w,i) for w,i in adj[v] if w!=p]
        for w,i in ch:visit(w,v)
        O=[]
        for w,i in ch:
            X=[]
            if (w,0) in ways:
                X.append((v,w,i,0))
                if i not in required:X.append((None,w,i,0))
            if (w,1) in ways:X.append((w,w,i,1))
            O.append(X)
        for pin in (0,1):
            for B in product(*O):
                if pin+sum(o==v for o,w,i,h in B) in degrees:
                    ways[v,pin]=B
                    break
    def collect(v,h):
        for o,w,i,k in ways[v,h]:
            if o is not None:answer[i]=o
            collect(w,k)
    answer={}
    for v in adj:
        if v in seen:continue
        visit(v,None)
        if (v,0) not in ways:return None
        collect(v,0)
    assert required<=answer.keys()
    return answer

def line_graph_check(edges, required):
    """Independent exact disjoint adjacent-pair cover of required edges."""
    A={i:{j for j,e in enumerate(edges)
          if i!=j and set(edges[i])&set(e)} for i in range(len(edges))}
    def f(left,need):
        if not need:return True
        i=min(need,key=lambda e:len(A[e]&left))
        return any(f(left-{i,j},need-{i,j}) for j in (A[i]&left))
    return f(set(A),set(required))
