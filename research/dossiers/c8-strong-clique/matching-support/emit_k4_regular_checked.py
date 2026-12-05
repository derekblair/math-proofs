"""Emit bounded batches of numeric regular-scope certificates."""
from itertools import combinations
from pathlib import Path
import sys

start,end=map(int,sys.argv[2:4])
with_types = "--header" in sys.argv[4:]
f=Path(__file__).with_name('k4_simplified.py')
text=f.read_text()
exec(text[:text.index('rows = ')])
rows=Path(sys.argv[1]).read_text().splitlines()
print('''
namespace C8Skeleton.ContactMask
open Ports Finset
set_option maxHeartbeats 0
set_option maxRecDepth 30000
''')
if with_types:
  print('''structure PairedRowData where
  chart : Graph
  paths : List (ContactPath 4)
  do6 : Bool
  do7 : Bool
  do8 : Bool
  do9 : Bool

def regularRowCheck (row : PairedRowData) : Bool :=
  ((decide (row.chart.length = 8) && decide (OutsideZero (k := 4) row.chart)) &&
    decide (∀ i : Fin 8, rowCount (k := 4) row.chart i < 8)) &&
  (row.paths.all (fun p => cycleWitness (oneOutsideGraph row.chart p.left p.right) p.cycle)) &&
  (!row.do6 || decide (regularPaired row.chart row.paths 6)) &&
  (!row.do7 || decide (regularPaired row.chart row.paths 7)) &&
  (!row.do8 || decide (regularPaired row.chart row.paths 8)) &&
  (!row.do9 || decide (regularPaired row.chart row.paths 9))
''')
print(f'def pairedNumericRows{start}To{end} : List PairedRowData := [')
stat=[0,0,0,0]
for row in range(start,end):
    g=list(map(int,rows[row].split(';')[0].split()[2:]))
    z=len(candidate_edges(g)); ds=[v.bit_count() for v in g]
    ty=list(relevant_masks(g))
    def path6(i,j):
        def go(v,rest,n,seq):
            if n==1:return seq+[j] if g[v]>>j&1 else None
            for u in sorted(rest):
                if g[v]>>u&1 and (p:=go(u,rest-{u},n-1,seq+[u])):return p
        return go(i,set(range(8))-{i,j},6,[i])
    obs=[(i,j,sum(a<<(4*q) for q,a in enumerate([8]+p))) for i,j in combinations(range(8),2) if (p:=path6(i,j))]
    assert len(obs)==sum(bool(path(g,i,j,6)) for i,j in combinations(range(8),2))
    checks=[]
    for d in range(6,10):
        b=23 if d==6 else 7*d-21
        good=max(ds)<=d and pair_budget(z,[d-x for x in ds],[(t,p) for t,p,c in ty if c<=d])<=b
        if d==9: good=good and checks[-1]=="false"
        checks.append(str(good).lower());stat[d-6]+=good
    obsLit=', '.join(f'⟨{i},{j},{w}⟩' for i,j,w in obs)
    print(f'  ⟨{g}, [{obsLit}], '+', '.join(checks)+'⟩'+(',' if row+1<end else ''))
print(f''']
theorem pairedNumericCheck{start}To{end} : pairedNumericRows{start}To{end}.all regularRowCheck = true := by
  decide +kernel
#print axioms pairedNumericCheck{start}To{end}
-- Regular scope counts at caps 6, 7, 8, and 9: {stat}
end C8Skeleton.ContactMask''')
