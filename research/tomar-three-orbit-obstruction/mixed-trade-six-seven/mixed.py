"""Exact mixed six/seven-missing-line terminal; genuine default, abstract replay opt-in."""
from itertools import combinations
from five import binary_covers,five
from pencil import covers, valid_kts
from mixed_plan import CAP,geometry
from residual import OFF,anchor,blocks,byLine,edge,r,validate

def matchings(opts):
    """Bijections of 9 distinct current rows to 9 blocks of one color."""
    o=[frozenset(x) for x in opts]
    def go(rem,used,A):
        if not rem:
            yield tuple(A[k] for k in range(9)); return
        k=min(rem,key=lambda i:len(o[i]-used))
        for b in sorted(o[k]-used):
            A[k]=b
            yield from go(rem-{k},used|{b},A)
            del A[k]
    yield from go(set(range(9)),set(),{})

def mixed(L,E,T,*,abstract_control=False,audit=None,mode="matching"):
    L=tuple(sorted(L))
    E=frozenset(E)
    if len(L) not in (6,7) or len(set(L))!=len(L) or not all(isinstance(l,int) and 0<=l<13 for l in L) or not validate(L,E):
        raise ValueError("not a degree-valid six/seven-line residual")
    if T is None and not abstract_control:raise ValueError("no triple data")
    if T is not None and (not valid_kts(T) or any(set(T[a])&set(T[b]) for a,b in E)):
        raise ValueError("not a valid Kirkman triple graph")
    mode=str(mode)
    if mode not in ("matching","direct"):raise ValueError("unknown mode")
    cap,target,tailcap,l,i,steps,left,C=geometry(L)
    degree=[d for p,d,j in steps]
    A=C[i]
    root=anchor(L,l,E,A)
    need={b for c in OFF[l] for b in blocks(c)}
    if audit is None:audit={}
    audit.update(line=l,anchors=len(A),degrees=degree,target_cap=target,tail_cap=tailcap,
                 product_cap=cap,matching_branches=[0]*len(steps),prefix_states=0,covers=0,answers=0,last_rows=0)
    if root is None:return
    adj=[[tuple(b for b in blocks(c) if edge(v,b) in E) for c in range(13)] for v in range(117)]
    R=[[r(L,a,b) for b in range(13)] for a in range(13)]
    def opts(row,c):
        sl=min((adj[b][c] for b in row.values()),key=len)
        return tuple(x for x in sl if all(edge(x,b) in E for b in row.values()))
    def extend(row,c,x,H):
        q={**row,c:x}
        rem=set(H)-{c}
        while rem:
            a,b=min((a,b) for a in rem for b in H if b in q and R[a][b]==1)
            z,=adj[q[b]][a]
            if any(edge(z,v) not in E for v in q.values()):return None
            q[a]=z;rem.remove(a)
        return q
    def finish(row,rem):
        if not rem:
            yield tuple(sorted(row.values()));return
        c=min(rem,key=lambda j:len(opts(row,j)))
        for b in opts(row,c):
            yield from finish({**row,c:b},rem-{c})
    def choose(k,rows):
        if k==len(steps):
            audit["prefix_states"]+=1
            rem=set(OFF[l])-set(rows[0])
            prefix=set(rows[0]); ds=[min(R[a][c] for a in prefix) for c in rem]
            assert len(rem)<=3 or len(rem)+sum(d>2 for d in ds)<=7
            out=[]
            for row in rows:
                valid=list(finish(row,rem))
                if T is not None:assert len(valid)<=(1 if len(rem)<=3 else 2)
                out.extend(valid)
            audit["last_rows"]=max(len(out),audit["last_rows"])
            if T is not None:yield from binary_covers(out,need,blocks(A[0]))
            else:yield from covers(out,need)
            return
        c,d,h=steps[k]
        sets=[opts(row,c) for row in rows]
        assert all(len(s)<=d for s in sets)
        ct=0
        for M in matchings(sets):
            ct+=1
            audit["matching_branches"][k]+=1
            proj=[extend(row,c,b,C[h]) for row,b in zip(rows,M)]
            if any(q is None for q in proj):continue
            yield from choose(k+1,proj)
        assert ct<=CAP[d]
    if mode=="direct":
        rem=set(OFF[l])-set(A)
        rows=[a for q in root for a in finish(q,rem)]
        audit["last_rows"]=len(rows)
        it=covers(rows,need)
    else:
        it=choose(0,root)
    for cand in it:
        audit["covers"]+=1
        proc=E-byLine([cand])
        shorter=five if len(L)==6 else mixed
        for end in shorter([p for p in L if p!=l],proc,T,abstract_control=abstract_control):
            out={l:cand,**end}
            assert byLine(out.values())==E
            audit["answers"]+=1
            yield out
    if T is not None:
        assert audit["covers"]<=target and audit["answers"]<=cap

def cli():
    import argparse,json
    ap=argparse.ArgumentParser(description="Exact mixed six/seven-missing-lines Tomar residual solver")
    ap.add_argument("json",help="input containing triples, missing lines and residual edges")
    ap.add_argument("--mode",choices=("matching","direct"),default="matching")
    a=ap.parse_args()
    with open(a.json) as f:j=json.load(f)
    audit={}
    for p in mixed(j["missing"],map(lambda e:edge(*e),j["edges"]),j["triples"],mode=a.mode,audit=audit):
        print(json.dumps(p,sort_keys=True))
    import sys
    print(json.dumps(audit,sort_keys=True),file=sys.stderr)
if __name__=="__main__":cli()
