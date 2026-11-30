from itertools import combinations, product
from random import Random
from marked_rect import marked_count

def affected(G, T, D, Q):
    if not T: return 0
    S={v for e in T for v in e}
    H={e:w for e,w in G.items() if any(v in S for v in e)}
    names=sorted({v for e in H for v in e})
    ids={v:i for i,v in enumerate(names)}
    G0={(ids[a],ids[b]):w for (a,b),w in H.items()}
    T0={(ids[a],ids[b]) for a,b in T}
    return marked_count(len(names),G0,T0,D,Q)

def update(graph, old_total, batch, D, Q):
    # Entries (edge, replacement weight), None deletes, last edit wins.
    replacements=dict(batch)
    S={e for e,x in replacements.items() if x != graph.get(e)}
    if not S: return graph, old_total
    minus=affected(graph,{e for e in S if e in graph},D,Q)
    new=graph.copy()
    for e in S:
        x=replacements[e]
        if x is None: new.pop(e)
        else: new[e]=x
    plus=affected(new,{e for e in S if e in new},D,Q)
    return new, old_total-minus+plus

def direct(n,W):
    return sum(W[a,b]*W[b,c]*W[a,c] for a,b,c in combinations(range(n),3)
               if (a,b) in W and (b,c) in W and (a,c) in W)

if __name__=='__main__':
    E=list(combinations(range(4),2))
    masks=[{e:1 for e,s in zip(E,w) if s} for w in product(range(2),repeat=len(E))]
    for A,B in product(masks,repeat=2):
        edits=[(e,B.get(e)) for e in E]
        U,k=update(A,direct(4,A),edits,1,1)
        assert U==B and k==direct(4,B)
    R=Random(9044)
    checks=0
    for _ in range(100):
        n=R.randrange(3,20); A={}; v=0
        E=list(combinations(range(n),2))
        for k in range(25):
            edits=[(R.choice(E),R.choice([None,-2,-1,0,1,2])) for _ in range(R.randrange(50))]
            B=A.copy()
            for e,w in edits:
                if w is None: B.pop(e,None)
                else: B[e]=w
            A,v=update(A,v,edits,R.randrange(1,4),R.randrange(1,4))
            assert A==B and v==direct(n,B)
            checks+=1
    print(len(masks)**2,'exhaustive Boolean old/new pairs;',checks,'random signed sequential batches')
