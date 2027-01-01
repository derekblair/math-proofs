import MathProofs.HasseJump.BagDistrictGuardCost
import MathProofs.HasseJump.BagBankTime

/-! # Families on which one degree always enables component search

The order size can help pay for the local enumeration. No bound on
the number of components is imposed.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling)

noncomputable def demand (P : Poset) :=
  (Blocks.largest P+1)^(treewidth (HasseAdj P.code.rel)+1)

def Fits (A : Poset → Prop) :=
  PolyIn (fun x : {P : Poset // A P} => demand x.val) Power.scale

theorem lift_power (P : Poset) :
    (Blocks.largest P+1)^(ceiling (treewidth (HasseAdj P.code.rel))+1) ≤ demand P ^ 6 := by
  rw [demand,← pow_mul]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold ceiling; omega)

/-- The degree in the original order-size test suffices for the largest
component test as well. The overall order size can be arbitrary. -/
theorem active_of_small_components (d : ℕ) (P : Poset)
    (h : Blocks.largest P+1 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    active d P = true := by
  let t := guess P.code
  have upper : treewidth (HasseAdj P.code.rel) ≤ 5*(t+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have le : treewidth (HasseAdj P.code.rel)+6 ≤ universeIndex t+4 := by
    unfold universeIndex
    omega
  refine (check_iff d t P).mpr ?_
  have step : (Blocks.largest P+1)^(ceiling t+1) ≤ Q (universeIndex t)^d := by
    refine (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left le d)) _).trans ?_
    rw [Q,← pow_mul,← pow_mul,Nat.mul_comm d]
    apply Nat.pow_le_pow_right (by omega : 0 < universeIndex t + 4)
    exact Nat.mul_le_mul_right d (by unfold ceiling universeIndex; omega)
  exact step.trans (Nat.pow_le_pow_left
    ((Nat.le_add_right _ P.code.N).trans (Nat.le_succ _)) d)

theorem guarded_exact (K d : ℕ) (P : Poset)
    (h : treewidth (HasseAdj P.code.rel) ≤ K ∨
      Blocks.largest P+1 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K d P).2.2.2.length = 2*P.code.N+1 := by
  rw [guarded_eq]
  cases e : active d P with
  | true => exact (automaticJoint_spec P).2.2.2
  | false =>
    have le := h.resolve_right fun small => Bool.false_ne_true (e.symm.trans
      (active_of_small_components d P small))
    exact Slices.adaptive_exact K d P (.inl le)

theorem region_exact (K d : ℕ) (P : Poset)
    (h : demand P ≤ (Power.base P + P.code.N + 1)^d) :
    active (6*d) P = true ∧ guarded K (6*d) P = automaticJoint P := by
  let w := treewidth (HasseAdj P.code.rel)
  let t := guess P.code
  have upper : w ≤ 5*(t+1) := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have lo : t ≤ w := (guess_spec P).1
  have small : Power.base P ≤ Q (universeIndex t) := by
    change (w+2)^(w+1) ≤ (universeIndex t+4)^(2*universeIndex t+4)
    unfold universeIndex
    exact (Nat.pow_le_pow_left (by omega : w+2 ≤ 5*(t+1)+1+1+4) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ok : active (6*d) P = true := by
    refine (check_iff (6*d) t P).mpr ?_
    have cap : ceiling t+1 ≤ ceiling w+1 := by unfold ceiling; omega
    refine (Nat.pow_le_pow_right (Nat.succ_pos _) cap).trans
      ((lift_power P).trans ((Nat.pow_le_pow_left h 6).trans ?_))
    rw [budget,← pow_mul,Nat.mul_comm d]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right small _)) _
  exact ⟨ok,by rw [guarded_eq,ok] <;> rfl⟩

variable {A : Poset → Prop}

theorem active_of_fits (h : Fits A) : ∃ d, ∀ P, A P → active d P = true := by
  obtain ⟨C,e,le⟩ := h
  refine ⟨6*(C+e),fun P hp => (region_exact 0 (C+e) P ?_).1⟩
  have a := Power.base_ge P
  have b : 2 ≤ Power.base P + P.code.N + 1 := by omega
  have coeff : C ≤ (Power.base P + P.code.N + 1)^C :=
    (show C < 2^C from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left b _)
  rw [pow_add]
  exact (le ⟨P,hp⟩).trans (Nat.mul_le_mul_right _ coeff)

theorem power_poly {X : Type} {u s : X → ℕ} (p : PolyIn u s) (j : ℕ) :
    PolyIn (fun x => u x ^ j) s := by
  have q : PolyIn (fun i : ℕ => i^j) id :=
    ⟨1,j,fun i => by rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ i) _⟩
  exact PolyIn.comp (f := u) q p

theorem width_poly (A : Poset → Prop) :
    PolyIn (fun x : {P : Poset // A P} =>
      Q (universeIndex (treewidth (HasseAdj x.val.code.rel)))) Power.scale := by
  have b : PolyIn (fun x : {P : Poset // A P} => Power.base x.val) Power.scale :=
    PolyIn.self.mono fun x => Nat.le_add_right (Power.base x.val) x.val.code.N
  refine (power_poly b 73).mono fun x => ?_
  apply (Nat.le_succ _).trans
  dsimp only [Power.base]
  rw [← pow_mul,Nat.mul_comm _ 73]
  exact width_factor _

theorem uniform_iff (A : Poset → Prop) :
    (∃ d, ∀ P, A P → active d P = true) ↔ Fits A := by
  refine ⟨?_,active_of_fits⟩
  rintro ⟨d,all⟩
  have n : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Fits
  refine (power_poly (((width_poly A).add n).add (PolyIn.const 1)) d).mono fun x => ?_
  let P := x.val
  have hi : treewidth (HasseAdj P.code.rel) ≤ ceiling (guess P.code) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  exact (Nat.pow_le_pow_right (Nat.succ_pos (Blocks.largest P)) (Nat.succ_le_succ hi)).trans
    (((check_iff d (guess P.code) P).mp (all P x.property)).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right (guess_budget P).1 _)) _))

end HasseJump.Frontier.Exact.District
