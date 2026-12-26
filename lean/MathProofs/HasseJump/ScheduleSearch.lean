import MathProofs.HasseJump.TraversalCost

/-! # Schedule search without a supplied width

The first successful guess certifies a schedule. It need not equal the
treewidth. The bound on the final traversal excludes the search itself.
-/
namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Binary Transport

/-- Test in increasing order. The endpoint is the fallback. -/
def seek (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, i => i
  | n+1, i => if ok i then i else seek ok n (i+1)

theorem seek_spec (ok : ℕ → Bool) (n i t : ℕ) (lo : i ≤ t) (hi : t ≤ i+n)
    (success : ok t = true) :
    seek ok n i ≤ t ∧ ok (seek ok n i) = true := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = t := by omega
    exact ⟨le_rfl,success⟩
  | succ n ih =>
    rw [seek]
    split
    · exact ⟨lo,by assumption⟩
    rename_i failed
    have ne : i ≠ t := fun e => failed (e.symm ▸ success)
    exact ih (i+1) (by omega) (by omega)

def guess (p : PosetCode) :=
  seek (accepts (List.finRange p.N) (Covers p.rel)) p.N 0

theorem guess_spec (p : Poset) :
    guess p.code ≤ treewidth (HasseAdj p.code.rel) ∧
      accepts (List.finRange p.code.N) (Covers p.code.rel) (guess p.code) = true := by
  let G := HasseAdj p.code.rel
  have upper : treewidth G ≤ p.code.N := by
    have h := treewidthLE_of_treedepth (treedepthLE_card G)
    exact (Nat.sInf_le (s := {t | TreewidthLE G t}) h).trans
      (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
  obtain ⟨D⟩ := treewidth_attained G
  have width : TreewidthLE (Covers p.code.rel) (treewidth G) :=
    ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,D.small,D.home,D.occurs,D.above,D.connected,
      fun x y e => D.edge x y (.inl e)⟩⟩
  exact seek_spec (accepts (List.finRange p.code.N) (Covers p.code.rel))
    p.code.N 0 (treewidth G) (Nat.zero_le _) (by omega)
    (accepts_of_width (List.finRange p.code.N) _ (by simp) (List.nodup_finRange _) width)

def selectInput (p : Poset) (r : Matrix) : Input :=
  ⟨(p,guess p.code,r),(guess_spec p).2⟩

/-- Return an optimal vertex list from just the coded order and binary weights. -/
def automatic (p : Poset) (r : Matrix) := solve (selectInput p r)

theorem automatic_correct (p : Poset) (r : Matrix) :
    ∃ v ∈ exts p.code.rel Finset.univ, automatic p r = v.map Fin.val ∧
      ∀ z ∈ exts p.code.rel Finset.univ, bumpWeight p.code.rel (scores p.code.N r) z ≤
        bumpWeight p.code.rel (scores p.code.N r) v :=
  solve_correct (selectInput p r)

theorem automatic_fits (p : Poset) :
    let P := p.code
    ∃ f ≤ P.N, (plan (List.range P.N) (coverRows P) (guess P)).Fits
      (5*(guess P+1)+1) f :=
  accepted_fits (selectInput p [])

/-- This charges the call to solve after the guess has been found.
The search is outside the Runs assertion. -/
theorem selected_time (M : CostModel) :
    ∃ (time : Input → ℕ) (C E : ℕ), M.Runs solve time ∧
      ∀ p r, time (selectInput p r) ≤
        C * ((Q (universeIndex (treewidth (HasseAdj p.code.rel))) + 1) *
          (p.code.N + csize r + 1))^E := by
  obtain ⟨time,C,E,run,h⟩ := solve_width_time M
  refine ⟨time,C,E,run,fun p r => (h (selectInput p r)).trans ?_⟩
  have mono : universeIndex (guess p.code) ≤ universeIndex (treewidth (HasseAdj p.code.rel)) := by
    have := (guess_spec p).1
    unfold universeIndex
    omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Q_mono mono))) _)

end HasseJump.Frontier.Transfer.Traversal
