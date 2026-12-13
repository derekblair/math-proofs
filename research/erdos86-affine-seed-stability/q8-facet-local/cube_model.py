from itertools import combinations

def edges(n):
    return [(x,x|(1<<d)) for x in range(1<<n) for d in range(n) if not x>>d&1]
def squares(n):
    for x in range(1<<n):
        for a,b in combinations([1<<d for d in range(n) if not x>>d&1],2):
            yield frozenset(((x,x|a),(x,x|b),(x|a,x|a|b),(x|b,x|a|b)))
E8=set(edges(8)); Q8=list(squares(8)); E7=edges(7); EIDX={e:i for i,e in enumerate(E7)}
assert len(Q8)==1792 and len(E7)==448

def verify_cube(G,val=682):
    assert len(G)==val and G<=E8 and all(not S<=G for S in Q8)

def facets(G,axis):
    mask=(1<<axis)-1
    def compress(x): return (x&mask)|((x>>(axis+1))<<axis)
    F=[set(),set()]; con=set()
    for a,b in G:
        if a^b==1<<axis: con.add(compress(a))
        else: F[a>>axis&1].add((compress(a),compress(b)))
    return F,con

def assemble(F,con,axis):
    mask=(1<<axis)-1
    def expand(x,s): return (x&mask)|((x&~mask)<<1)|(s<<axis)
    return frozenset({(expand(u,s),expand(v,s)) for s in range(2) for u,v in F[s]}
                    |{(expand(u,0),expand(u,1)) for u in con})

def maximum_connectors(F):
    """Independent enumeration via a maximum matching and implication closure."""
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for u,v in sorted(F[0]&F[1]):
        if u not in adj:u,v=v,u
        adj[u].append(v)
    right={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen:continue
            seen.add(y)
            if y not in right or augment(right[y],seen):
                right[y]=x
                return True
        return False
    for x in adj:augment(x,set())
    R=sorted(right)
    ir={y:i for i,y in enumerate(R)}
    il={right[y]:i for i,y in enumerate(R)}
    n=len(R)
    impl={(i,b):set() for i in range(n) for b in (0,1)}
    forces=[]
    for x,ys in adj.items():
        for y in ys:
            if x not in il:
                assert y in ir
                forces.append((ir[y],1))
            elif y not in ir:forces.append((il[x],0))
            else:
                i,j=il[x],ir[y]
                impl[i,1].add((j,1));impl[j,0].add((i,0))
    def propagate(st,todo):
        st=dict(st);todo=list(todo)
        while todo:
            i,b=todo.pop()
            if i in st:
                if st[i]!=b:return None
            else:
                st[i]=b;todo.extend(impl[i,b])
        return st
    unmatched=set(range(128))-(set(il)|set(ir))
    def enum(st):
        if len(st)==n:
            yield unmatched|{right[y] if st[i] else y for i,y in enumerate(R)}
            return
        i=next(i for i in range(n) if i not in st)
        for b in (0,1):
            next_st=propagate(st,[(i,b)])
            if next_st is not None:yield from enum(next_st)
    st=propagate({},forces);assert st is not None
    return 128-n,enum(st)
