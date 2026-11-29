"""Render exact terminal-image contradictions into Init-only Lean batches."""
import importlib.util, json, sys
from pathlib import Path

def load_verify(atlas):
    spec = importlib.util.spec_from_file_location("checked_atlas",atlas/"verify.py")
    assert spec and spec.loader
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
def vec(xs):
    return "[" + ",".join(map(str,xs)) + "]"
def main():
    atlas,events,out = map(Path,sys.argv[1:4])
    m = load_verify(atlas)
    data = {kind:m.generators(kind) for kind in ('C9','C3sq')}
    out.mkdir(exist_ok=True)
    terms=[]
    for line in events.read_text().splitlines():
        x=json.loads(line)
        if x[4]!="terminal-image":continue
        kind,k,b,node,_,row,ans=x
        mod,D,_,zero,T,_,pairs=data[kind][k]
        i,j=pairs[b]
        assert tuple(ans)!=zero
        assert tuple((sum(T[a][c]*row[c+2] for c in range(D))-row[a+2]
                      +row[0]*i[a]+row[1]*j[a])%mod for a in range(D))==tuple(ans)
        terms.append("  ⟨"+str(mod)+",["+ ",".join(map(vec,T)) +"],"+
                     ",".join(map(vec,(i,j,row,ans)))+"⟩")
    for group,start in enumerate(range(0,len(terms),2048)):
        rows=terms[start:start+2048]
        file=out/f"AtlasImages{group:02d}.lean"
        with file.open("w") as f:
            f.write("prelude\nimport AtlasImageChecker\nnamespace AtlasImages"+str(group)+"\n")
            f.write("open AtlasImageChecker\nset_option maxRecDepth 5000\nset_option maxHeartbeats 0\n")
            for k,l in enumerate(range(0,len(rows),64)):
                batch=rows[l:l+64]
                f.write(f"def b{k} : List ImageReport := [\n"+",\n".join(batch)+"\n]\n")
                f.write(f"theorem ok{k} : batchValid b{k} = true := by decide\n")
            f.write("#print axioms ok0\nend AtlasImages"+str(group)+"\n")
    print("Lean terminal nonzero image reports",len(terms))
if __name__=="__main__":main()
