"""Four-pencil residual solver. Input graph is exact residual, not an arbitrary graph."""
from itertools import combinations, product
from residual import OFF, blocks, byLine, color, complete, edge, validate

def is_pencil(L):
    return len(L)==len(set(L))==4 and all(isinstance(l,int) and 0<=l<13 for l in L) and any(all(c not in OFF[l] for l in L) for c in range(13))

def valid_kts(T):
    return len(T)==117 and all(len(set(t))==3 and all(0<=x<27 for x in t) for t in T) and all(
        len({x for b in blocks(c) for x in T[b]})==27 for c in range(13)) and len({
        edge(x,y) for u in T for x,y in combinations(u,2)})==351

def pieces(L,l):
    common={c for c in range(13) if all(c not in OFF[m] for m in L)}
    assert len(common)==1
    return [sorted(set(range(13))-OFF[m]-common) for m in L if m!=l]

def prepare(L,E,T):
    L=tuple(sorted(L)); E=frozenset(E)
    if not is_pencil(L) or not validate(L,E): raise ValueError("not a degree-valid pencil")
    if T is not None and (not valid_kts(T) or any(set(T[u])&set(T[v]) for u,v in E)):
        raise ValueError("not a valid Kirkman triple graph")
    return L,E

def candidates(L,E,T,l=None):
    if l is None: l=L[0]
    A,B,C=pieces(L,l)
    adj=[[tuple(b for b in blocks(c) if edge(a,b) in E)
          for c in range(13)] for a in range(117)]
    def cluster(cs,row):
        if not cs:
            yield tuple(row); return
        c,*tail=cs
        opts=min((adj[v][c] for v in row),key=len)
        for a in opts:
            if all(edge(a,v) in E for v in row):
                yield from cluster(tail,(*row,a))
    result=[]
    for x in blocks(A[0]):
        prefixes=0
        for y in adj[x][B[0]]:
            added=len(result)
            for prefix in cluster([*A[1:],*B[1:]],(x,y)):
                prefixes+=1
                ext=list(cluster(C,prefix))
                if T is not None: assert len(ext)<=1 # rigorous local Steiner trade lemma
                result.extend(tuple(sorted(row)) for row in ext)
            if T is not None: assert len(result)-added<=2
        assert prefixes<=32
    if T is not None: assert len(result)<=36
    assert len(set(result))==len(result)
    return result

def covers(cs, need):
    D={v:[] for v in need}
    I=[frozenset(c) for c in cs]
    for i,row in enumerate(cs):
        for b in row: D[b].append(i)
    def go(left, selection):
        if not left:
            yield tuple(selection);return
        opts=None
        for b in sorted(left):
            x=[i for i in D[b] if I[i]<=left]
            if not x: return
            if opts is None or len(x)<len(opts):
                opts=x
                if len(x)==1:break
        for i in opts:
            yield from go(left-I[i],(*selection,cs[i]))
    return go(frozenset(D),())

def pencil(L,E,T,*,limit=None,abstract_control=False,audit=None):
    """Exact by default (limit=None); limits (if used) only bound emitted positives.
    Abstract mode treats E as disjointness without KTS and does NOT assert 288 cap."""
    if T is None and not abstract_control: raise ValueError("no triple data")
    L,E=prepare(L,E,T)
    l=L[0]; out=0
    cs=candidates(L,E,T,l)
    if audit is not None: audit.update(candidates=len(cs), covers=0, answers=0)
    for group in covers(cs,(b for c in OFF[l] for b in blocks(c))):
        if audit is not None: audit['covers']+=1
        new_edges=byLine([group])
        rem=complete([j for j in L if j!=l], E-new_edges,T)
        if rem is None: continue
        answer={l:group, **rem}
        assert byLine(answer.values())==E
        out+=1
        if audit is not None: audit['answers']+=1
        yield answer
        if limit is not None and out>=limit: return


def from_partial(T, assigned):
    """Validate nine assigned orthogonal resolutions; return their exact residual."""
    if not valid_kts(T): raise ValueError("not a KTS")
    if any(not 0<=l<13 for l in assigned): raise ValueError("bad line index")
    L=tuple(sorted(set(range(13))-set(assigned)))
    if not is_pencil(L): raise ValueError("assigned set does not leave a 4-pencil")
    eligible={edge(a,b) for a,b in combinations(range(117),2)
              if color(a)!=color(b) and not set(T[a])&set(T[b])}
    for l,classes in assigned.items():
        if len(classes)!=9 or any(len(row)!=9 or {color(x) for x in row}!=OFF[l] for row in classes):
            raise ValueError("off-line colors not partitioned by an assigned resolution")
        need={b for c in OFF[l] for b in blocks(c)}
        if {x for row in classes for x in row}!=need:
            raise ValueError("blocks repeated or omitted")
    try:
        used=byLine(assigned.values())
    except AssertionError as e:
        raise ValueError("incompatible assigned resolutions") from e
    if not used<=eligible:
        raise ValueError("assigned resolution uses ineligible pair")
    E=eligible-used
    assert validate(L,E)
    return L,E

def cli():
    import argparse,json
    ap=argparse.ArgumentParser(description="Exact order-3 projective pencil residual completion")
    ap.add_argument("json", help="input containing triples and either assigned or missing+edges")
    args=ap.parse_args()
    with open(args.json) as f: j=json.load(f)
    T=j["triples"]
    if "assigned" in j:
        L,E=from_partial(T,{int(l):rows for l,rows in j["assigned"].items()})
    else:
        L=j["missing"]; E={edge(*q) for q in j["edges"]}
    audit={}
    for a in pencil(L,E,T,audit=audit): print(json.dumps(a,sort_keys=True))
    import sys
    print(json.dumps(audit,sort_keys=True),file=sys.stderr)

if __name__=="__main__":
    cli()
