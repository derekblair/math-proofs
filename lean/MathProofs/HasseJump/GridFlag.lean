import MathProofs.HasseJump.GridReduction
import MathProofs.HasseJump.CliqueSignedCost

/-! # Asking only for the validity of one index

For a positive source parameter test index one in the padded instance.
For parameter zero test index zero. These cases avoid both a large
index and the need to read a potentially large count.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param CountProgram
open Binary (Word)
open Biclique (Batch Output)

abbrev Input := Targets.Source × Batch
abbrev Replies := List Word × List (Bool × Word) × List Output

def trial (neg : Bool) (q : GraphCode × ℕ) : Input :=
  (query true neg q,[],[],[bif decide (q.2 = 0) then [] else [true]])

def flag (y : Replies) := (y.2.2.getD 0 (false,[],[])).1

def batches (d : Bool) : Parameterized where
  I := Input
  size := Biclique.measure
  param x := width d x.1.1

def firstValid (d : Bool) : ParamProblem where
  toParameterized := batches d
  Yes x := flag (Biclique.run x) = true

theorem flag_iff (neg : Bool) (q : GraphCode × ℕ) :
    flag (Biclique.run (trial neg q)) = true ↔ clique.Yes q := by
  classical
  let x := query true neg q
  let i : Word := bif decide (q.2 = 0) then [] else [true]
  have value : Binary.value i = skip q.2 := by
    unfold i skip
    cases decide (q.2 = 0) <;> rfl
  have bit : flag (Biclique.run (trial neg q)) = Biclique.valid (Biclique.pack x) i := by
    change (Biclique.seek (Biclique.pack x) i).1 = _
    rw [Biclique.seek]
    cases Biclique.valid (Biclique.pack x) i <;> rfl
  rw [bit,Biclique.valid_iff x.1 x.2,value]
  change (seek neg q).val.2 < count (seek neg q).val.1 ↔ _
  rw [← suffix_positive false (seek neg q)]
  change 0 < (suffix false).value (seek neg q) ↔ _
  rw [← suffix_count]
  change 0 < Nat.card {s : Finset (Fin q.1.m) // q.1.graph.IsNClique q.2 s} ↔
    ∃ s : Finset (Fin q.1.m), q.1.graph.IsNClique q.2 s
  rw [Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  exact ⟨fun ⟨s⟩ => ⟨s.val,s.property⟩,fun ⟨s,h⟩ => ⟨⟨s,h⟩⟩⟩

theorem pts_trial {M : CostModel} (neg : Bool) : PTS M (trial neg) := by
  have bit : PTS M fun q : GraphCode × ℕ => decide (q.2 = 0) := PTS.snd.eq' (PTS.const 0)
  have i := PTS.cond' bit (PTS.const ([] : Word)) (PTS.const [true])
  exact (pts_query true neg).pair ((PTS.const []).pair ((PTS.const []).pair (i.cons' (PTS.const []))))

theorem measure_le (x : Input) : Biclique.measure x ≤ csize x := by
  have n : x.1.1.code.N ≤ csize x.1.1 := x.1.1.code.N_le_csize
  change x.1.1.code.N + csize x.1.2 + csize x.2 ≤
    csize x.1.1 + csize x.1.2 + 1 + csize x.2 + 1
  omega

def flagReduction (M : CostModel) (d neg : Bool) :
    FPTReduction M clique (firstValid d) where
  map := trial neg
  correct q := (flag_iff neg q).symm
  computable := FPTComputable.of_pt (pts_trial neg).1 polyIn_csize_clique
  paramBound k := 4 * blocks k + 1
  param_le q := width_bound d q.2 q.1.m
  size_le := by
    obtain ⟨c,e,b⟩ := PolyIn.comp (f := id) (pts_trial (M := M) neg).2 polyIn_csize_clique
    exact ⟨fun _ => c,e,fun q => (measure_le (trial neg q)).trans (b q)⟩

theorem hard_flag (M : CostModel) (d : Bool) : W1Hard M (firstValid d) :=
  (w1Hard_clique M).trans (flagReduction M d false)

end HasseJump.Clique.Grid
