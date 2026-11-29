"""Render finite numerical identities for kernel replay; no native_decide."""
import json, sys
from pathlib import Path

def render(x):
    return "[" + ",".join(map(str,x)) + "]"
def term(r):
    _,_,_,_,role,rows,target,d,cs = r
    assert role in ("child-basis","return","terminal-properness","terminal-nonzero-image")
    return "  ⟨"+str(d)+","+render(target)+",["+",".join(
        "("+str(c)+","+render(row)+")" for c,row in zip(cs,rows)
    )+"]⟩"
def main():
    source, out = sys.argv[1:3]
    out = Path(out)
    out.mkdir(exist_ok=True)
    rows = [r for line in Path(source).read_text().splitlines()
            if (r:=json.loads(line))[4]!="terminal-image"]
    for group,start in enumerate(range(0,len(rows),2048)):
        group_rows=rows[start:start+2048]
        with (out/f"AtlasArithmetic{group:02d}.lean").open("w") as f:
            f.write("prelude\nimport IntegerWitnessChecker\n\nnamespace AtlasArithmetic"+str(group)+"\n")
            f.write("open IntegerWitnessChecker\nset_option maxRecDepth 5000\nset_option maxHeartbeats 0\n")
            for i,l in enumerate(range(0,len(group_rows),64)):
                batch=group_rows[l:l+64]
                f.write(f"def b{i} : List Witness := [\n"+",\n".join(map(term,batch))+"\n]\n")
                f.write(f"theorem ok{i} : batchValid b{i} = true := by decide\n")
            f.write("#print axioms ok0\nend AtlasArithmetic"+str(group)+"\n")
    print("Lean numeric witness rows",len(rows))
if __name__=="__main__":
    main()
