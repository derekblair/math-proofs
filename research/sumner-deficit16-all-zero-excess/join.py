"""Check exact disjoint shape accounting against the preceding weighted ledger."""
import json
from pathlib import Path
sec = {
    "seven": {"4+10":819320, "1+6+7":55136,"1+5+8":32338,"2+6+6":2256,
              "1+1+6+6":1128,"4+4+6":530,"4+5+5":105},
    "four": {"5+9":243607,"6+8":459168,"7+7":399926,"1+13":6461},
    "single": {"14":320560},
}
ledger, shapes = map(json.loads, Path("PARENT-OUTWARD.log").read_text().splitlines())
complete = {}
for k,g in sec.items():
    assert not set(g)&set(complete)
    complete.update(g)
    print(k, sum(g.values()))
assert complete == dict(shapes)
gap=sum(complete.values())
assert gap==ledger["misses"][14]==2340535
assert sum(ledger[k][14] for k in ("center","arm","misses"))==ledger["related"][14]
assert 5534243534+gap==5536584069
assert 5534243531+sum(complete.values())-complete["14"]==5536263506
assert 5534243531+gap==5536584066
assert 4888405760+sum(complete.values())-complete["14"]==4890425735
print("Full stable shape join:",gap,"residual raw words; all 12 shapes accounted for")
