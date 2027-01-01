import JumpStarEmit

/-! # Costing the explicit emission from a Boolean graph matrix -/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork
open HasseJump.AnchorOrder (Batch)

variable {M : CostModel}

abbrev Spec := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Pairs × Pairs

def fields (q : Tables) : Spec :=
  let k := q.1
  let n := q.2.1
  (k,n,q.2.2.1.length,radixB k n,radixC k n,radixU k n,radixH k n,
    radixW k n,q.2.2.1,q.2.2.2)

theorem pts_fields : PTS M fields := by
  have k : PTS M fun q : Tables => q.1 := PTS.fst
  have n : PTS M fun q : Tables => q.2.1 := PTS.snd.fst'
  have ps : PTS M fun q : Tables => q.2.2.1 := PTS.snd.snd'.fst'
  have es : PTS M fun q : Tables => q.2.2.2 := PTS.snd.snd'.snd'
  have one : PTS M fun _ : Tables => (1 : ℕ) := PTS.const 1
  have two : PTS M fun _ : Tables => (2 : ℕ) := PTS.const 2
  have kk := k.pow 2
  have nn := n.pow 2
  have B := (k.mul nn).add one
  have A := (B.mul n).add nn
  have C := (k.mul A).add one
  have U := ((kk.mul (one.add C)).mul A).add one
  have H := (((two.mul kk).mul nn).add (two.mul kk)).add (PTS.const 3)
  have Q := (((one.add (kk.mul nn)).add (kk.mul (U.add one))).add
    ((two.mul kk).mul n)).add (k.mul n)
  have P := U.add ((k.mul (one.add C)).mul A)
  have W := (Q.mul P).add one
  exact k.pair (n.pair (ps.length'.pair (B.pair (C.pair
    (U.pair (H.pair (W.pair (ps.pair es))))))))

def generate (q : Spec) :=
  keys q.1 q.2.1 q.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2

def generateOne (q : Spec × Key) :=
  emit q.1.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1
    q.1.2.2.2.2.2.2.1 q.1.2.2.2.2.2.2.2.1 q.1.2.2.2.2.2.2.2.2.1 q.2

def generateAll (q : Spec) := (generate q).map fun s => generateOne (q,s)

theorem pts_generate : PTS M generate := by
  unfold generate keys
  pts

theorem pts_generateOne : PTS M generateOne := by
  unfold generateOne emit vertex
  pts

theorem pts_generateAll : PTS M generateAll :=
  PTS.map₂ (F := fun q s => generateOne (q,s)) pts_generate pts_generateOne

theorem pts_packet : PTS M packet := by
  have k : PTS M fun q : Spec => q.1 := PTS.fst
  have m : PTS M fun q : Spec => q.2.2.1 := PTS.snd.snd'.fst'
  have U : PTS M fun q : Spec => q.2.2.2.2.2.1 := by pts
  have H : PTS M fun q : Spec => q.2.2.2.2.2.2.1 := by pts
  have W : PTS M fun q : Spec => q.2.2.2.2.2.2.2.1 := by pts
  have K := ((PTS.const 1).add ((PTS.const 2).mul m)).add k
  have T := (W.mul (H.add ((PTS.const 2).mul m))).add U
  have total := (PTS.map₂ (F := fun _ (s : HasseJump.AnchorOrder.Item) => s.2.2)
    (pts_generateAll (M := M)) PTS.snd.snd'.snd').sum'
  have D := (((PTS.const 2).add K).add ((T.add (PTS.const 1)).add total)).add PTS.snd.fst'
  exact ((pts_tables (M := M)).comp pts_fields).comp
    (k.pair (D.pair (K.pair (T.pair pts_generateAll))))

#print axioms Spec
#print axioms fields
#print axioms pts_fields
#print axioms generate
#print axioms generateOne
#print axioms generateAll
#print axioms pts_generate
#print axioms pts_generateOne
#print axioms pts_generateAll
#print axioms pts_packet
end JumpStar.Matrix
