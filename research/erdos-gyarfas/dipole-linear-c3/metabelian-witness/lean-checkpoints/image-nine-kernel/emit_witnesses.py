"""Extract proof data from the published nine-image atlas replay.

The older verifier determines graph profiles and indexing. This independent
producer gives exact integer witnesses for every positive membership relied
on, including every child-basis row after a collision. It does not yet
compile the resulting DAG and profile semantics into Lean.
"""
from collections import Counter
from pathlib import Path
import hashlib, json, sys
from integer_witness import witness, check

def main():
    if len(sys.argv) not in (3,5):
        raise SystemExit("usage: emit_witnesses.py ATLAS_DIR WITNESSES.jsonl [C9|C3sq CLASS_ID]")
    atlas = Path(sys.argv[1]).resolve()
    src = (atlas / "verify.py").read_text()
    out = Path(sys.argv[2])
    counts = Counter()
    denoms = Counter()
    digest = hashlib.sha256()

    with out.open("wb") as stream:
        def line(obj):
            b = (json.dumps(obj,separators=(",", ":")) + "\n").encode("utf-8")
            digest.update(b)
            stream.write(b)

        def prove(kind,k,base,node,role,H,t):
            cert = witness(H,t)
            if cert is None:
                return False
            d,c = cert
            assert check(H,t,d,c)
            counts[role] += 1
            denoms[d] += 1
            line([kind,k,base,node,role,H,t,d,c])
            return True

        def image_terminal(kind,k,base,node,H,N,Z):
            for h in H:
                a = N(h)
                if a != Z:
                    line([kind,k,base,node,"terminal-image",h,a])
                    counts["terminal-image"] += 1
                    return True
            return False

        def swap(old,new):
            nonlocal src
            if src.count(old) != 1:
                raise ValueError("Published source anchor changed: " + old[:60])
            src = src.replace(old,new)

        swap("bad=any(N(d)!=Z for d in H)",
             "bad=image_terminal(kind,idx_chart,i0,idx,H,N,Z)")
        swap("m,D,V,Z,A,Ai=data[:6];dim=D+2",
             "m,D,V,Z,A,Ai=data[:6];dim=D+2;idx_chart=idx")
        swap("bad=any(member(H,(0,0,*u))for u in V if u!=Z)",
             "bad=any(prove(kind,idx_chart,i0,idx,'terminal-nonzero-image',H,(0,0,*u))for u in V if u!=Z)")
        swap("bad=any(member(H,(u,v,*z))for u,v in ((1,0),(0,1))for z in V)",
             "bad=any(prove(kind,idx_chart,i0,idx,'terminal-properness',H,(u,v,*z))for u,v in ((1,0),(0,1))for z in V)")
        swap("assert member(H,z) and len(children)==len(edges)",
             "assert member(H,z) and prove(kind,idx_chart,i0,idx,'return',H,z) and len(children)==len(edges)")
        swap("assert H!=C\n            walk(j0,C)",
             "assert H!=C\n            for row in C: assert prove(kind,idx_chart,i0,idx,'child-basis',H+(x,),row)\n            walk(j0,C)")
        ns = {"__file__":str(atlas/"verify.py"),"__name__":"__main__",
              "prove":prove,"image_terminal":image_terminal}
        old_argv = sys.argv
        try:
            sys.argv = [str(atlas/"verify.py")] + old_argv[3:]
            exec(compile(src,str(atlas/"verify.py"),"exec"),ns)
        finally:
            sys.argv = old_argv
    print("explicit witness roles", dict(sorted(counts.items())))
    print("2-adic denominators",dict(sorted(denoms.items())))
    print("sha256",digest.hexdigest())

if __name__ == "__main__":
    main()
