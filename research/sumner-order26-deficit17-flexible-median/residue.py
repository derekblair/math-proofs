import sys,json,pathlib
d=pathlib.Path(sys.argv[1])
p=d/'Peter-Sumner-D17-N26-ExteriorInsertion'
old={r['index']:r for r in map(json.loads,(p/'RESIDUE.ndjson').read_text().splitlines())}
for r in map(json.loads,(d/'FLEX.ndjson').read_text().splitlines()):
    i=r['index'];w=r['pass']
    if not w:continue
    assert w<=old[i]['open']
    old[i]['open']-=w
old={i:r for i,r in old.items() if r['open']}
assert sum(r['open'] for r in old.values())==137847220
pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps(r,sort_keys=True)+'\n' for _,r in sorted(old.items())))
