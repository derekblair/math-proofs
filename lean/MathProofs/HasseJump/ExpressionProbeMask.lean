import MathProofs.HasseJump.ExpressionProbeValueTime
import MathProofs.HasseJump.ExpressionQuotientTime

/-! # Encoding a prefix of a cut matrix as an order

Keep the original names and direct each retained edge from the selected
side to its complement. No two such edges compose, so every edge is a
cover and the order has height at most two.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param
open Frontier.Transfer (pts_member)

abbrev Mask := Poset × List ℕ × ℕ

private def maskedCell (q : Mask) (i j : ℕ) :=
  let g := coverRows q.1.code
  decide (i ∈ q.2.1) && (!decide (j ∈ q.2.1) &&
    (decide (j < q.2.2) && (entry g i j || entry g j i)))

private theorem cell_iff (q : Mask) (x y : Fin q.1.code.N) :
    maskedCell q x.val y.val = true ↔ x.val ∈ q.2.1 ∧ y.val ∉ q.2.1 ∧
      y.val < q.2.2 ∧ Profiles.target false q.1 x y := by
  simp only [maskedCell,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,Profiles.target,Bool.cond_false,Bool.or_eq_true,
    entry_coverRows,coversB_eq_true,und]

def masked (q : Mask) : Poset where
  code := ⟨q.1.code.N,fun i j => maskedCell q i.val j.val⟩
  isPoset := by
    change IsStrictOrder (Fin q.1.code.N) (fun i j => maskedCell q i.val j.val = true)
    refine { irrefl := ?_, trans := ?_ }
    · intro i h
      have a := (cell_iff q i i).mp h
      exact a.2.1 a.1
    · intro i j k h g
      exact (((cell_iff q i j).mp h).2.1 ((cell_iff q j k).mp g).1).elim

theorem masked_height (q : Mask) : HeightLE (masked q).code.rel 2 := by
  refine heightLE_of_rank (fun x : Fin q.1.code.N => if x.val ∈ q.2.1 then 0 else 1) 1 ?_ ?_
  · intro x y h
    have a := (cell_iff q x y).mp h
    simp only [if_pos a.1,if_neg a.2.1,Nat.zero_lt_one]
  · intro x
    split <;> decide

theorem masked_edge (p : Poset) (s : List ℕ) (m : ℕ) (x y : Fin p.code.N)
    (hx : x.val ∈ s) (hy : y.val ∉ s) :
    Profiles.target false (masked (p,s,m)) x y ↔ y.val < m ∧ Profiles.target false p x y := by
  change (Covers (masked (p,s,m)).code.rel x y ∨ Covers (masked (p,s,m)).code.rel y x) ↔ _
  constructor
  · rintro (h | h)
    · exact ((cell_iff (p,s,m) x y).mp h.1).2.2
    · exact (hy ((cell_iff (p,s,m) y x).mp h.1).1).elim
  · intro h
    refine Or.inl ⟨(cell_iff (p,s,m) x y).mpr ⟨hx,hy,h⟩,?_⟩
    intro z l r
    exact ((cell_iff (p,s,m) x z).mp l).2.1 ((cell_iff (p,s,m) z y).mp r).1

theorem pts_masked {M : CostModel} : PTS M masked := by
  have p : PTS M fun q : Mask × ℕ × ℕ => q.1.1 := PTS.fst.fst'
  have s : PTS M fun q : Mask × ℕ × ℕ => q.1.2.1 := PTS.fst.snd'.fst'
  have m : PTS M fun q : Mask × ℕ × ℕ => q.1.2.2 := PTS.fst.snd'.snd'
  have i : PTS M fun q : Mask × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : Mask × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  have g := (p.comp pts_posetCode).comp pts_coverRows
  have arcs := (pts_entry g i j).or' (pts_entry g j i)
  have cells : PTS M fun q : Mask × ℕ × ℕ => maskedCell q.1 q.2.1 q.2.2 :=
    (pts_member s i).and' ((pts_member s j).not'.and' ((PTS.lt' j m).and' arcs))
  have rows : PTS M fun q : Mask => Param.matrixOf (List.range q.1.code.N) (maskedCell q) :=
    PTS.matrixOf (rel := fun q : Mask × ℕ × ℕ => maskedCell q.1 q.2.1 q.2.2)
      (PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)) cells.1
  refine rows.recode fun q => ?_
  change enc ((masked q).code.N,rowsOf (masked q).code.lt) =
    enc (Param.matrixOf (List.range (masked q).code.N) (maskedCell q))
  rw [rowsOf_eq_range (masked q).code.lt (maskedCell q) (fun _ _ => rfl),
    Param.matrixOf,List.length_range]

end HasseJump.Clique.Search.Probe.Numeric
