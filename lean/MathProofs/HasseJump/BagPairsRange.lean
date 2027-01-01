import MathProofs.HasseJump.BagPairsCover

/-! # Exact search and local vertex cover growth

The degree in the power test increases by just one when the local
cover number is bounded by a fixed power of the width plus six.
Neither the cover number nor the covers are machine inputs.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling)
open District (budget power_poly width_poly)

noncomputable def demand (P : Poset) :=
  (coverNumber P+1)^(treewidth (HasseAdj P.code.rel)+1)

def Fits (A : Poset → Prop) :=
  PolyIn (fun x : {P : Poset // A P} => demand x.val) Power.scale

theorem base_bound (P : Poset) (t b : ℕ) (pos : 1 ≤ b) (cap : coverNumber P ≤ b) :
    largest P (ceiling t)+2 ≤ (universeIndex t+4)*(b*b) := by
  let L := ceiling t
  have s : b ≤ b*b := Nat.le_mul_of_pos_right b pos
  have sz : largest P L ≤ b + b*b*L := (largest_bound P L).trans
    (Nat.add_le_add cap (Nat.mul_le_mul_right L (Nat.mul_le_mul cap cap)))
  have eq : universeIndex t + 4 = L+6 := rfl
  rw [eq,Nat.add_mul,Nat.mul_comm L]
  change largest P L+2 ≤ _
  omega

theorem active_of_covers (d : ℕ) (P : Poset)
    (h : coverNumber P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    active (d+1) P = true := by
  let t := guess P.code
  let b := universeIndex t + 4
  have upper : treewidth (HasseAdj P.code.rel) ≤ 5*(t+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have big : treewidth (HasseAdj P.code.rel)+6 ≤ b := by unfold b universeIndex; omega
  have pos : 0 < b := by omega
  have base : largest P (ceiling t)+2 ≤ b^(2*d+1) := by
    rw [pow_succ',Nat.mul_comm 2 d,pow_mul,sq]
    exact base_bound P t _ (Nat.one_le_pow _ _ pos) (h.trans (Nat.pow_le_pow_left big _))
  have step : (largest P (ceiling t)+2)^(ceiling t+1) ≤ Q (universeIndex t)^(d+1) := by
    refine (Nat.pow_le_pow_left base _).trans ?_
    rw [Q,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right pos
    calc
      _ ≤ (2*(d+1))*(ceiling t+1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2*(ceiling t+1))*(d+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold ceiling universeIndex; omega)
  exact (check_iff _ _ _).mpr (step.trans
    (Nat.pow_le_pow_left ((Nat.le_add_right _ P.code.N).trans (Nat.le_succ _)) _))

theorem guarded_exact (K d : ℕ) (P : Poset)
    (h : treewidth (HasseAdj P.code.rel) ≤ K ∨
      coverNumber P ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (guarded K (d+1) P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K (d+1) P).2.2.2.length = 2*P.code.N+1 := by
  rw [guarded_eq]
  cases e : active (d+1) P with
  | true => exact (active_exact P).2.2.2
  | false =>
    have le := h.resolve_right fun small => Bool.false_ne_true (e.symm.trans
      (active_of_covers d P small))
    exact District.guarded_exact K (d+1) P (.inl le)

theorem power_bound (P : Poset) :
    let t := guess P.code
    (largest P (ceiling t)+2)^(ceiling t+1) ≤ Q (universeIndex t) * demand P ^ 12 := by
  let w := treewidth (HasseAdj P.code.rel)
  let t := guess P.code
  let b := coverNumber P + 1
  have le : t ≤ w := (guess_spec P).1
  refine (Nat.pow_le_pow_left (base_bound P t b (Nat.succ_pos _) (Nat.le_succ _))
    (ceiling t+1)).trans ?_
  rw [mul_pow]
  refine Nat.mul_le_mul ?_ ?_
  · rw [Q]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold ceiling universeIndex; omega)
  · change (b*b) ^ (ceiling t+1) ≤ (b^(w+1))^12
    rw [← sq,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold ceiling; omega)

theorem active_of_fits {A : Poset → Prop} (h : Fits A) :
    ∃ d, ∀ P, A P → active d P = true := by
  obtain ⟨C,e,le⟩ := h
  refine ⟨1+(C+e)*12,fun P hp => ?_⟩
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
  refine (check_iff _ _ _).mpr ((power_bound P).trans ?_)
  change Q (universeIndex t) * demand P ^ 12 ≤ b^(1+(C+e)*12)
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul ((Nat.le_add_right _ P.code.N).trans (Nat.le_succ _))
    (Nat.pow_le_pow_left lim _)

theorem uniform_iff (A : Poset → Prop) :
    (∃ d, ∀ P, A P → active d P = true) ↔ Fits A := by
  refine ⟨?_,active_of_fits⟩
  rintro ⟨d,all⟩
  have n : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Fits
  refine (power_poly (((width_poly A).add n).add (PolyIn.const 1)) d).mono fun x => ?_
  let P := x.val
  let L := ceiling (guess P.code)
  have hi : treewidth (HasseAdj P.code.rel) ≤ L :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have cap : coverNumber P+1 ≤ largest P L+2 :=
    Nat.succ_le_succ ((cover_le_largest P L hi).trans (Nat.le_succ _))
  exact (Nat.pow_le_pow_left cap _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hi)).trans
      (((check_iff d (guess P.code) P).mp (all P x.property)).trans
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right (guess_budget P).1 _)) _)))

end HasseJump.Frontier.Exact.Pairs
