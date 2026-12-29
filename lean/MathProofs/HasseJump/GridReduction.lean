import MathProofs.HasseJump.GridCorrect
import MathProofs.HasseJump.GridCost

/-! # Hardness in either minimum Hasse palette

The two reductions have the same target type. For optimization the
integer is a score threshold. For counting it is the number of winners
skipped, hence also the zero-based index for the positivity question.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param CountProgram
open WeightedCNF (Problem Parsimonious SharpW1 cliques cliques_hard)

abbrev Request := {p : Targets.Source × ℕ // p.1.1.code.height ≤ 2}

instance requestCode : Code Request := Code.via Subtype.val Subtype.val_injective

def ask (neg : Bool) (q : GraphCode × ℕ) : Request :=
  ⟨(query false neg q,blocks q.2),short _ _⟩

def skip (k : ℕ) := bif decide (k = 0) then 0 else 1

def seek (neg : Bool) (q : GraphCode × ℕ) : Request :=
  ⟨(query true neg q,skip q.2),short _ _⟩

variable {M : CostModel}

theorem pts_ask (neg : Bool) : PTS M (ask neg) := by
  have cost : PTS M fun q : GraphCode × ℕ => blocks q.2 := by unfold blocks; pts
  exact ((pts_query false neg).pair cost).recode fun _ => rfl

theorem pts_seek (neg : Bool) : PTS M (seek neg) := by
  have cost : PTS M fun q : GraphCode × ℕ => skip q.2 := by unfold skip; pts
  exact ((pts_query true neg).pair cost).recode fun _ => rfl

def width (d : Bool) (p : Poset) :=
  bif d then Search.directedWidth p else Search.coverWidth p

theorem width_bound (d : Bool) (k n : ℕ) : width d (order k n) ≤ 4 * blocks k + 1 := by
  obtain ⟨h,b⟩ := widths k n
  cases d
  · exact h.trans b
  · exact b

def base (d : Bool) : Parameterized where
  I := Request
  size := csize
  param q := width d q.val.1.1

def scoreProblem (d : Bool) : ParamProblem where
  toParameterized := base d
  Yes q := Reaches q.val.1 q.val.2

noncomputable def suffix (d : Bool) : Problem where
  base := base d
  value q := count q.val.1 - q.val.2

theorem suffix_count (d neg : Bool) (q : GraphCode × ℕ) :
    cliques.value q = (suffix d).value (seek neg q) := by
  change _ = count (query true neg (q.1,q.2)) - skip q.2
  rw [full_count]
  by_cases h : q.2 = 0
  · rw [if_pos h,skip,decide_eq_true h,Bool.cond_true,Nat.add_sub_cancel] <;> rfl
  · rw [if_neg h,skip,decide_eq_false h,Bool.cond_false,Nat.add_sub_cancel] <;> rfl

theorem suffix_positive (d : Bool) (q : Request) :
    (suffix d).positive.Yes q ↔ q.val.2 < count q.val.1 := by
  change 0 < count q.val.1 - q.val.2 ↔ _
  omega

private theorem written {f : GraphCode × ℕ → Request} (h : PTS M f) :
    FPTBound clique.toParameterized (fun q => csize (f q)) := by
  obtain ⟨c,e,b⟩ := PolyIn.comp (f := id) h.2 polyIn_csize_clique
  exact ⟨fun _ => c,e,b⟩

def reduction (M : CostModel) (d neg : Bool) :
    FPTReduction M clique (scoreProblem d) where
  map := ask neg
  correct q := (threshold q.1 q.2 neg).symm
  computable := FPTComputable.of_pt (pts_ask neg).1 polyIn_csize_clique
  paramBound k := 4 * blocks k + 1
  param_le q := width_bound d q.2 q.1.m
  size_le := written (pts_ask (M := M) neg)

noncomputable def counting (M : CostModel) (d neg : Bool) : Parsimonious M cliques (suffix d) :=
  Parsimonious.ofMap (P := cliques) (Q := suffix d) (seek neg) (suffix_count d neg)
    (FPTComputable.of_pt (pts_seek neg).1 polyIn_csize_clique)
    (fun k => 4 * blocks k + 1) (fun q => width_bound d q.2 q.1.m)
    (written (pts_seek (M := M) neg))

theorem hard_score (M : CostModel) (d : Bool) : W1Hard M (scoreProblem d) :=
  (w1Hard_clique M).trans (reduction M d false)

theorem hard_count (d : Bool) {P : Problem} (h : SharpW1 M P) :
    Nonempty (Parsimonious M P (suffix d)) := by
  obtain ⟨f⟩ := cliques_hard h
  exact ⟨f.trans (counting M d false)⟩

end HasseJump.Clique.Grid
