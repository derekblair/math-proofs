"""Generate small kernel-checked declarations from any proposed boundary list."""
from pathlib import Path
import sys

if len(sys.argv)!=3:
    raise SystemExit("usage: make-kernel-batches.py ranks.txt output-directory")
ranks=list(map(int,Path(sys.argv[1]).read_text().split()))
d=Path(sys.argv[2])
assert len(ranks)==2848
assert 5725 < ranks[0] and ranks[-1]+1<=33554432
assert all(x<y for x,y in zip(ranks,ranks[1:]))
(d/'RankBatches.lean').write_text('''import StrictMajority
namespace RankBatches

def checkBatch (j : Nat) : List Nat → Bool
  | [] => true
  | r::rs => StrictMajority.separates j r && checkBatch (j+1) rs

theorem checkBatch_append (j : Nat) (a b : List Nat) :
    checkBatch j (a++b) = (checkBatch j a && checkBatch (j+a.length) b) := by
  induction a generalizing j with
  | nil => simp [checkBatch]
  | cons r rs ih =>
    simp only [List.cons_append, checkBatch, List.length_cons, ih, Bool.and_assoc]
    rw [show j+1+rs.length = j+(rs.length+1) by omega]

end RankBatches
''',encoding='utf8')
names=[]
for off in range(0,len(ranks),64):
    name=f'RankBlock{off//64:02d}'
    names.append(name)
    a=ranks[off:off+64]
    (d/(name+'.lean')).write_text(f'''import RankBatches
namespace {name}
def ranks : List Nat := {a}
theorem len : ranks.length = {len(a)} := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem good : RankBatches.checkBatch {off+1} ranks = true := by decide
end {name}
''',encoding='utf8')
modules='\n'.join('import '+n for n in names)
data=' ++ '.join(n+'.ranks' for n in names)
lens=', '.join(n+'.len' for n in names)
goods=', '.join(n+'.good' for n in names)
(d/'AllRanks.lean').write_text(f'''{modules}
set_option linter.unusedSimpArgs false
namespace StrictMajorityKernel
def allRanks : List Nat := {data}
theorem exactly_2848 : allRanks.length = 2848 := by
  simp only [allRanks, List.length_append, {lens}]
theorem all_boundaries : RankBatches.checkBatch 1 allRanks = true := by
  simp only [allRanks, RankBatches.checkBatch_append, List.length_append, {lens}, Nat.reduceAdd, {goods}, Bool.true_and, Bool.and_true]
#print axioms exactly_2848
#print axioms all_boundaries
end StrictMajorityKernel
''',encoding='utf8')
