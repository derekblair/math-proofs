from ast import literal_eval
from collections import Counter
from pathlib import Path
data=Path("Min11AbsoluteProfiles.lean").read_text().split("Nat × Nat)) := ",1)[1].split("set_option",1)[0].strip()
profiles=literal_eval(data)
assert len(profiles)==109
for j,p in enumerate(profiles):
    tokens=Path(f"k10-12/rep-11-7-{j}.base").read_text().split()
    assert len(tokens)==257 and tokens[0]=="rep"
    spectrum=[abs(int(x)) for x in tokens[129:]]
    assert sorted(Counter(spectrum).items())==p and sum(count for _,count in p)==128
print("terminal 109 exact source-to-histogram comparisons")
