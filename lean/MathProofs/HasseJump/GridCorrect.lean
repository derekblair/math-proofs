import MathProofs.HasseJump.GridQuery

/-! # A score threshold and an exact count on the numbered order -/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param CountProgram SignedDecisions
open Targets (Source signed)
open WeightedCNF (Cliques)

def Reaches (x : Source) (m : ℕ) : Prop :=
  ∃ S, Feasible (coversB x.1.code.rel) S ∧ (m : ℤ) ≤ score (signed x.1.code.N x.2) S

noncomputable def best (x : Source) :=
  maxSel (clip (signed x.1.code.N x.2)) (coversB x.1.code.rel)

noncomputable def count (x : Source) := (Biclique.family x.1 x.2).card

variable (g : GraphCode) (k : ℕ) (pad neg : Bool)

private local instance order_dec (n : ℕ) :
    DecidableRel (α := Site k n) (β := Site k n) (order k n).code.rel :=
  fun a b => inferInstanceAs (Decidable (wireBit k n a.val b.val = true))

private local instance order_strict (n : ℕ) :
    IsStrictOrder (Site k n) (order k n).code.rel := (order k n).isPoset

theorem choices :
    (∃ l r, Compatible forward (test (rule g k pad)) l r) ↔ Nonempty (Board (rule g k pad)) :=
  ⟨fun ⟨l,r,h⟩ => ⟨⟨(l,r),h⟩⟩,fun ⟨p⟩ => ⟨p.val.1,p.val.2,p.property⟩⟩

theorem available : ∃ l r, Compatible forward (test (rule g k true)) l r :=
  (choices g k true).mpr ⟨fill _ (sentinel g k)⟩

theorem threshold : Reaches (query false neg (g,k)) (blocks k) ↔ clique.Yes (g,k) := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  have h := quota_iff block val side forward (order k g.m).code.rel (weight g k false neg)
    (test (rule g k false)) (wiring k g.m) (rewards g k false neg) onto (forward_rank k)
  rw [show Fintype.card (Block k) = blocks k from Fintype.card_fin _] at h
  exact h.trans ((choices g k false).trans (board_iff g k))

theorem optimal : best (query pad neg (g,k)) = blocks k ↔ Nonempty (Board (rule g k pad)) := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  have h := optimum_iff block val side forward (order k g.m).code.rel (weight g k pad neg)
    (test (rule g k pad)) (wiring k g.m) (rewards g k pad neg) onto (forward_rank k)
  rw [show Fintype.card (Block k) = blocks k from Fintype.card_fin _] at h
  exact h.trans (choices g k pad)

theorem known : best (query true neg (g,k)) = blocks k :=
  (optimal g k true neg).mpr ⟨fill _ (sentinel g k)⟩

theorem full_count :
    count (query true neg (g,k)) = Nat.card (Cliques g.graph k) + (if k = 0 then 0 else 1) := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  have h := winner_count block val side forward (order k g.m).code.rel (weight g k true neg)
    (test (rule g k true)) (wiring k g.m) (rewards g k true neg) onto (forward_rank k)
    joint (available g k)
  exact h.trans ((Nat.card_congr (boardEquiv _ (diagonal g k true)).symm).trans (word_count g k))

theorem empty_prefix (x : Source) :
    Binary.value (Biclique.ask (Biclique.pack x) []) = count x := by
  have h := Biclique.ask_value x.1 x.2 [] (Nat.zero_le _)
  simpa only [List.zip_nil_right,List.reverse_nil,PrefixRank.fiber_nil,count] using h

/-- A threshold for actual weighted bumps using only the nonnegative matrix. -/
theorem weighted_extension :
    (∃ u ∈ exts (order k g.m).code.rel Finset.univ,
      blocks k ≤ selectionWeight (clip (weight g k false false))
        (selOf (order k g.m).code.rel (posUnder u))) ↔ clique.Yes (g,k) := by
  have : IsStrictOrder _ (order k g.m).code.rel := (order k g.m).isPoset
  rw [← threshold g k false]
  constructor
  · rintro ⟨u,m,le⟩
    let S := selOf (order k g.m).code.rel (posUnder u)
    have ok : Feasible (coversB (order k g.m).code.rel) S :=
      feasible_iff_realized.mpr ⟨u,m,fun _ _ h => h⟩
    have eq : trim (weight g k false false) S = S := by
      funext a c
      have h := binary g k false a c
      simp [trim,show 0 ≤ weight g k false false (a,c) by omega]
    have e := score_trim (weight g k false false) S
    rw [eq] at e
    exact ⟨S,ok,(Int.ofNat_le.mpr le).trans_eq e.symm⟩
  · rintro ⟨S,ok,lo⟩
    obtain ⟨u,m,_,_,hi⟩ :=
      weighted_optimum (order k g.m).code.rel (clip (weight g k false false))
    exact ⟨u,m,(Int.ofNat_le.mp (lo.trans (score_le (weight g k false false) S))).trans (hi S ok)⟩

end HasseJump.Clique.Grid
