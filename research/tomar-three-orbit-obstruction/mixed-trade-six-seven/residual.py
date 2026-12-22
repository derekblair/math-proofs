"""Exact residual completion on PG(2,3); abstract graph or verified KTS input."""
from itertools import combinations, product
V = list(product(range(3), repeat=3))
PG = [p for p in V if next((c for c in p if c), 0)==1]
DOT = lambda p,l: sum(a*b for a,b in zip(p,l))%3
OFF = [{c for c,p in enumerate(PG) if DOT(p,l)} for l in PG]
def edge(a,b): return tuple(sorted((a,b)))
def color(a): return a//9
def blocks(c): return tuple(range(9*c,9*c+9))
def er(l,c,d): return c in OFF[l] and d in OFF[l]
def r(lines,c,d): return sum(er(l,c,d) for l in lines)
def comps(L,l):
    todo=set(OFF[l]); out=[]
    while todo:
        root=min(todo); todo.remove(root); c=[root]
        for a in c:
            for b in sorted(todo):
                if r(L,a,b)==1: todo.remove(b); c.append(b)
        out.append(c)
    return sorted(out,key=lambda x:(-len(x),x))

def byLine(rowsets):
    out=set()
    for rows in rowsets:
        for row in rows:
            for a,b in combinations(row,2):
                u=edge(a,b)
                assert u not in out
                out.add(u)
    return out

def fixture(L):
    # Independent constructive graph model: edges used by shift-coded virtual classes.
    slopes={}
    for c in sorted(range(13),key=lambda d:-sum(r(L,a,d)>1 for a in range(13) if a!=d)):
        forbidden={h for a,h in slopes.items() if r(L,a,c)>1}
        slopes[c]=next(h for h in range(9) if h not in forbidden)
    # For four lines use F3² additive coordinates and slopes on two axes.
    def unpack(x): return (x//3,x%3)
    def pack(x): return 3*(x[0]%3)+x[1]%3
    def align(i,c,j):
        a,b=unpack(slopes[c]); u,v=unpack(j)
        # Multiplication in F9 = F3[t]/(t²+1).
        x,y=unpack(i)
        return 9*c+pack((u+x*a-y*b,v+x*b+y*a))
    out={l:[tuple(align(i,c,j) for c in sorted(OFF[l])) for j in range(9)]
         for i,l in enumerate(L)}
    E=byLine(out.values())
    assert validate(L,E)
    return E,out

def validate(L,E):
    if any(a<0 or b>=117 or color(a)==color(b) or a>=b for a,b in E): return False
    for c,d in combinations(range(13),2):
        t=r(L,c,d)
        if any(sum(edge(a,b) in E for b in blocks(d))!=t for a in blocks(c)): return False
        if any(sum(edge(a,b) in E for a in blocks(c))!=t for b in blocks(d)): return False
    return True

def anchor(L,l,E,component):
    rows=[]
    for a in blocks(component[0]):
        row={component[0]:a}
        for c in component[1:]:
            p=next(d for d in row if r(L,c,d)==1)
            q=[b for b in blocks(c) if edge(row[p],b) in E]
            if len(q)!=1: return None
            row[c]=q[0]
        if not all(edge(a,b) in E for a,b in combinations(row.values(),2)): return None
        rows.append(row)
    return rows

def confirm(l,rows,E):
    if len(rows)!=9 or any(set(row)!=OFF[l] for row in rows): return None
    if any(len({row[c] for row in rows})!=9 for c in OFF[l]): return None
    cl=[tuple(row[c] for c in sorted(row)) for row in rows]
    try: ef=byLine([cl])
    except AssertionError: return None
    return (cl,ef) if ef<=E else None

def concurrent(L,E,why=None):
    U=set.intersection(*(OFF[l] for l in L))
    assert len(L)==3 and len(U)==3
    rows={}
    for l in L:
        c=comps(L,l)[0]
        assert len(c)==6 and U.isdisjoint(c)
        rows[l]=anchor(L,l,E,c)
        if rows[l] is None: return None
    try: byLine([[tuple(row.values()) for row in rr] for rr in rows.values()])
    except AssertionError:
        if why is not None: why.append("repeated fixed pair")
        return None
    for l in L:
        m=next(o for o in L if o!=l)
        shared=OFF[l]&OFF[m]-U
        assert len(shared)==3
        for a in rows[l]:
            for c in U:
                opt=[v for v in blocks(c) if all(edge(a[d],v) in E for d in shared)]
                if len(opt)!=1:
                    if why is not None: why.append(("shared candidate count",len(opt)))
                    return None
                a[c]=opt[0]
    out={}
    for l,A in rows.items():
        x=confirm(l,A,E)
        if x is None: return None
        out[l],E1=x
        E=E-E1
    return out if not E else None

def complete(L,E,triples=None,why=None):
    L=list(L); E=set(E); out={}
    if not validate(L,E): return None
    if triples is not None:
        if len(triples)!=117 or any(len(set(a))!=3 or any(not 0<=u<27 for u in a) for a in triples): return None
        if any(len({u for a in blocks(c) for u in triples[a]})!=27 for c in range(13)): return None
        if len({edge(u,v) for t in triples for u,v in combinations(t,2)})!=351: return None
        if any(set(triples[a])&set(triples[b]) for a,b in E): return None
    while L:
        if len(L)==3 and len(set.intersection(*(OFF[l] for l in L)))==3:
            answer=concurrent(L,E,why)
            return None if answer is None else out|answer
        n,l,cs=max((len(c:=comps(L,l)[0]),l,c) for l in L)
        if n<9 and (n<6 or triples is None):
            return NotImplemented  # graph-only model need not have Steiner uniqueness
        A=anchor(L,l,E,cs)
        if A is None: return None
        remain=sorted(OFF[l]-set(cs))
        for row in A:
            opts=[[b for b in blocks(t) if all(edge(v,b) in E for v in row.values())] for t in remain]
            valid=[bs for bs in product(*opts) if all(edge(a,b) in E for a,b in combinations(bs,2))]
            if len(valid)!=1: return None
            row.update(zip(remain,valid[0]))
        x=confirm(l,A,E)
        if x is None: return None
        out[l],E1=x
        E-=E1; L.remove(l)
        assert validate(L,E)
    return out if not E else None

def mask_census():
    from collections import Counter
    S={():True}
    for k in range(1,14):
        summary=Counter()
        has_anchor=0
        for L in combinations(range(13),k):
            case=tuple(len(OFF[l]) for l in L)
            assert all(x==9 for x in case)
            pg_anchor=[l for l in L if len(comps(L,l)[0])>=6]
            has_anchor+=bool(pg_anchor)
            good=(len(L)==3 and len(set.intersection(*(OFF[l] for l in L)))==3) or any(S[tuple(a for a in L if a!=l)] for l in pg_anchor)
            S[L]=good
            summary[good]+=1
        print(k, has_anchor,summary[True],summary[False])
    return S

def demo():
    from json import load
    with open("THREE-WITNESS.json") as f: w=load(f)
    triples=sum(w["parallel"],[])
    # Translate the labels of the regression fixture to this program's canonical color chart.
    ids={tuple(sorted(t)):9*PG.index(tuple(w["labels"][c]))+j
         for c,q in enumerate(w["parallel"]) for j,t in enumerate(q)}
    V=[None]*117
    for t,i in ids.items(): V[i]=list(t)
    L=[PG.index(tuple(l)) for l in w["lines"]]
    W={l:[tuple(ids[tuple(sorted(t))] for t in row) for row in rows]
       for l,rows in zip(L,w["orthogonal"])}
    compare=lambda a,b: a.keys()==b.keys() and all({frozenset(t) for t in a[l]}=={frozenset(t) for t in b[l]} for l in a)
    assert compare(complete(L,byLine(W.values()),V),W)
    print("exact 972-edge #8.2 regression, no prior ten resolutions asserted")
    for k in range(1,4):
        for S in combinations(range(13),k):
            E,W=fixture(S)
            assert compare(complete(S,E),W), (k,S)
    print("independent synthetic all 377 masks of sizes one, two and three recovered exactly")
    four=0
    for L in combinations(range(13),4):
        g=[l for l in L if len(comps(L,l)[0])>=6]
        if not g: continue
        E,W=fixture(L)
        for l in g:
            c=comps(L,l)[0]
            rows=anchor(L,l,E,c)
            assert rows is not None
            assert {frozenset(row.values()) for row in rows}=={frozenset(a for a in row if color(a) in c) for row in W[l]}
        four+=1
    assert four==702
    print("four-line synthetic control: all 702 nonpencil masks, every eligible forced-core projection exact")
    L=next(s for s in combinations(range(13),3) if len(set.intersection(*(OFF[l] for l in s)))==3)
    E,W=fixture(L)
    assert complete(L,set(list(E)[1:])) is None  # violates exact residual degree
    U=set.intersection(*(OFF[l] for l in L))
    l,m=L[:2]; c=min(U)
    P=sorted(OFF[l]&OFF[m]-U)
    x=W[l][0]
    # 2-regular replacements on the three anchored color pairs, all three
    # giving the same 2-set at the target l-slot. Degrees remain exact.
    K=set(E)
    for d in P:
        K={e for e in K if {color(e[0]),color(e[1])}!={d,c}}
        a=next(j for j in x if color(j)==d)
        K|={edge(9*d+(a+i)%9,9*c+(i+j)%9) for i in range(9) for j in [0,1]}
    assert validate(L,K)
    assert all(edge(next(a for a in x if color(a)==d),9*c+b) in K for d in P for b in (0,1))
    why=[]
    assert complete(L,K,why=why) is None and why==[("shared candidate count",2)],why
    print("negative controls: missing edge rejected; degree-preserving 2-candidate plateau rejected by shared-anchor pigeonhole")

if __name__=="__main__":
    import sys
    if sys.argv[1:]==["census"]:
        print("missing masks_with_exclusive_component_ge6 fully_peeled not_fully_peeled")
        mask_census()
    else:
        demo()
