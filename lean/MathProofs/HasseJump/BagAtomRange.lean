import MathProofs.HasseJump.BagAtomGuardCost

/-! # Uniform activation at the actual retained population -/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling)
open District (budget power_poly width_poly)

def Fits (A : Poset → Prop) :=
  PolyIn (fun x : {P : Poset // A P} => demand x.val) Power.scale

theorem active_of_population (d : ℕ) (P : Poset)
    (h : population P+2 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    active d P = true := by
  let t := guess P.code
  let w := treewidth (HasseAdj P.code.rel)
  have upper : w ≤ 5*(t+1) := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have le : w+6 ≤ universeIndex t+4 := by unfold universeIndex; omega
  refine (active_iff d P).mpr ?_
  have step : demand P ≤ Q (universeIndex t)^d := by
    change (population P+2)^(w+1) ≤ _
    refine (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left le d)) _).trans ?_
    rw [Q,← pow_mul,← pow_mul,Nat.mul_comm d]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right d
      (by unfold universeIndex; omega))
  exact step.trans (Nat.pow_le_pow_left
    ((Nat.le_add_right _ P.code.N).trans (Nat.le_succ _)) d)

theorem active_of_pairs (d : ℕ) (P : Poset) (h : Pairs.active d P = true) :
    active d P = true := by
  have hi : treewidth (HasseAdj P.code.rel) ≤ ceiling (guess P.code) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  exact (active_iff d P).mpr ((allowance_mono P hi).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (le_pairs P _) 2) _).trans
      ((Pairs.check_iff _ _ _).mp h)))

theorem exact_range (K d : ℕ) (P : Poset)
    (h : treewidth (HasseAdj P.code.rel) ≤ K ∨
      Pairs.coverNumber P ≤ (treewidth (HasseAdj P.code.rel)+6)^d ∨
      population P+2 ≤ (treewidth (HasseAdj P.code.rel)+6)^(d+1)) :
    (guarded K (d+1) P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K (d+1) P).2.2.2.length = 2*P.code.N+1 := by
  apply guarded_exact
  rcases h with low | cover | localSize
  · exact .inr (Pairs.guarded_exact K d P (.inl low))
  · exact .inl (active_of_pairs _ P (Pairs.active_of_covers d P cover))
  exact .inl (active_of_population _ P localSize)

theorem active_of_fits {A : Poset → Prop} (h : Fits A) :
    ∃ d, ∀ P, A P → active d P = true := by
  obtain ⟨C,e,le⟩ := h
  refine ⟨C+e,fun P hp => ?_⟩
  let t := guess P.code
  let w := treewidth (HasseAdj P.code.rel)
  let b := Q (universeIndex t) + P.code.N + 1
  have upper : w ≤ 5*(t+1) := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have small : Power.base P ≤ Q (universeIndex t) := by
    change (w+2)^(w+1) ≤ (universeIndex t+4)^(2*universeIndex t+4)
    unfold universeIndex
    exact (Nat.pow_le_pow_left (by omega : w+2 ≤ 5*(t+1)+1+1+4) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have base : Power.base P + P.code.N + 1 ≤ b :=
    Nat.succ_le_succ (Nat.add_le_add_right small _)
  have two : 2 ≤ b := by
    have := Power.base_ge P
    omega
  have coeff : C ≤ b^C := (show C < 2^C from Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left two _)
  have lim : demand P ≤ b^(C+e) := by
    rw [pow_add]
    exact (le ⟨P,hp⟩).trans (Nat.mul_le_mul coeff (Nat.pow_le_pow_left base _))
  exact (active_iff _ P).mpr lim

theorem uniform_iff (A : Poset → Prop) :
    (∃ d, ∀ P, A P → active d P = true) ↔ Fits A := by
  refine ⟨?_,active_of_fits⟩
  rintro ⟨d,all⟩
  have n : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Fits
  refine (power_poly (((width_poly A).add n).add (PolyIn.const 1)) d).mono fun x => ?_
  let P := x.val
  exact ((active_iff d P).mp (all P x.property)).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right (guess_budget P).1 _)) _)

end HasseJump.Frontier.Exact.Atoms
