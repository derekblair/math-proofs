import MathProofs.HasseJump.ExpressionChain
import MathProofs.HasseJump.ExpressionAssemblyWriter
import MathProofs.HasseJump.BagPowerGrowth

/-! # A fixed-palette obstruction to writing the local directories

All vertices of a nonempty total order are in one component and all
profiles are different. The explicit row format has exponential depth
even though three colours suffice for a single expression.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Frontier.Exact.Blocks
open Profiles (width quotient project rel_iff)

theorem total_demand (d : Bool) (p : Poset) (pos : 0 < p.code.N)
    (total : ∀ x y, x ≠ y → p.code.rel x y ∨ p.code.rel y x) :
    2^p.code.N ≤ demand d p := by
  let x : Fin p.code.N := ⟨0,pos⟩
  let i := label p x.val
  have hi : i < p.code.N := label_lt p x
  have same (y : Fin p.code.N) : label p y.val = i := by
    by_cases h : y = x
    · subst y
      rfl
    exact (total y x h).elim (label_rel p) (fun e => (label_rel p e).symm)
  choose a ha using fun y => locate p i y (same y)
  let q := part p i
  let f : Fin p.code.N → Fin (quotient q).code.N := fun y => project q (a y)
  have keep (y z) (h : p.code.rel y z) : (quotient q).code.rel (f y) (f z) := by
    refine (rel_iff q (a y) (a z)).mpr ?_
    change p.code.rel (name p i (a y)) (name p i (a z))
    rwa [ha,ha]
  have inject : Function.Injective f := by
    have : IsStrictOrder _ (quotient q).code.rel := (quotient q).isPoset
    intro y z eq
    by_contra ne
    rcases total y z ne with e | e
    · have h := keep y z e
      rw [eq] at h
      exact irrefl_of (quotient q).code.rel (f z) h
    · have h := keep z y e
      rw [eq] at h
      exact irrefl_of (quotient q).code.rel (f z) h
  have sz : p.code.N ≤ (quotient q).code.N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inject
  have hit : (width d q + 1)^(quotient q).code.N ≤ demand d p :=
    le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) sz).trans
    ((Nat.pow_le_pow_left (Nat.succ_le_succ (width_pos q d)) _).trans hit)

theorem chain_demand (d : Bool) {n : ℕ} (pos : 0 < n) : 2^n ≤ demand d (chain n) := by
  refine total_demand d (chain n) pos fun x y ne => ?_
  have diff : x.val ≠ y.val := fun e => ne (Fin.ext e)
  by_cases h : x.val < y.val
  · exact .inl ((chain_rel x y).mpr h)
  · exact .inr ((chain_rel y x).mpr (by omega))

theorem no_chain_writer (d : Bool) :
    ¬ Writer treeModel d (fun p => ∃ n, p = chain n) := by
  intro h
  obtain ⟨g,e,bound⟩ := demand_of_writer h
  let C := Param.sup g 3
  let b := (Frontier.Exact.Power.factor (C^2) (e*2) + e*2)*2
  let n := 2^b + 1
  have h₂ : 2^n ≤ C*(n+1)^e :=
    ((chain_demand d (Nat.succ_pos (2^b))).trans
      (bound (chain n) ⟨n,rfl⟩)).trans
        (Nat.mul_le_mul_right _ (Param.le_sup g (chain_width d n)))
  have h₃ : 3^n ≤ C^2 * (2+n+1)^(e*2) := by
    have side := Nat.pow_le_pow_left (by decide : 3 ≤ (2 : ℕ)^2) n
    rw [← pow_mul,Nat.mul_comm 2 n,pow_mul] at side
    have square := Nat.pow_le_pow_left h₂ 2
    rw [mul_pow] at square
    rw [pow_mul (2+n+1)]
    exact (side.trans square).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _))
  have cap : 3^n ≤ 2^b := Frontier.Exact.Power.absorb (by decide : 2 ≤ 2) h₃
  have bad : n ≤ 2^b :=
    (show n < 2^n from Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans cap)
  exact Nat.not_succ_le_self (2^b) bad

theorem no_writer (d : Bool) : ¬ Writer treeModel d (fun _ => True) := by
  rintro ⟨t,run,g,e,time⟩
  exact no_chain_writer d ⟨t,run,g,e,fun p _ => time p trivial⟩

end HasseJump.Clique.Search.Parts
