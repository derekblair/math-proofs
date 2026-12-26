import MathProofs.HasseJump.SlotGrid
import MathProofs.HasseJump.SlotIndex

/-! # Prefix counts from a grid of evaluations

For z = 1,...,n+1, sample the augmented histogram at z. Using a copies
of each slot required empty and b copies of each slot required occupied
gives two further grids with coordinates 1+az and 1+bz. A free slot
has that coordinate as its factor. Extract the highest possible exponent
in the first coordinate and the constant in the second.
-/

namespace HasseJump.Clique.Slots
open Finset PrefixRank Grid

def point (i : ℕ) : ℚ := (i : ℚ) + 1
def copies (i a : ℕ) : ℚ := 1 + (a : ℚ) * point i
def pick (j k : ℕ) : ℚ := if k = j then 1 else 0

theorem point_injective : Function.Injective point := by
  intro i j h
  unfold point at h
  have e : (i : ℚ) = j := add_right_cancel h
  exact Nat.cast_injective e

theorem copies_injective (i : ℕ) : Function.Injective (copies i) := by
  intro a b h
  have pos : 0 < point i :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one
  unfold copies at h
  have e : (a : ℚ) = b := mul_right_cancel₀ pos.ne' (add_left_cancel h)
  exact Nat.cast_injective e

abbrev Samples := ℕ → ℕ → ℕ → ℚ

def extract (n u v j : ℕ) (H : Samples) : ℚ :=
  applyGrid point n (pick j) fun i =>
    applyGrid (copies i) u (pick u) fun a =>
      applyGrid (copies i) v (pick 0) fun b => H a b i

def monomial (k r s : ℕ) : Samples :=
  fun a b i => point i ^ k * copies i a ^ r * copies i b ^ s

theorem extract_one {n u v k r s : ℕ} (j : ℕ) (hk : k ≤ n) (hr : r ≤ u) (hs : s ≤ v) :
    extract n u v j (monomial k r s) =
      if k = j ∧ r = u ∧ s = 0 then 1 else 0 := by
  have inner (i a : ℕ) :
      applyGrid (copies i) v (pick 0) (fun b => monomial k r s a b i) =
        point i ^ k * copies i a ^ r * pick 0 s := by
    unfold monomial
    rw [factor,power (copies_injective i) v _ hs]
  have mid (i : ℕ) :
      applyGrid (copies i) u (pick u)
        (fun a => point i ^ k * copies i a ^ r * pick 0 s) =
      (pick 0 s * pick u r) * point i ^ k := by
    have swap (a : ℕ) : point i ^ k * copies i a ^ r * pick 0 s =
        (point i ^ k * pick 0 s) * copies i a ^ r := by ring
    simp_rw [swap]
    rw [factor,power (copies_injective i) u _ hr]
    ring
  unfold extract
  simp_rw [inner,mid]
  rw [factor,power point_injective n _ hk]
  by_cases e : k = j <;> by_cases f : r = u <;> by_cases g : s = 0 <;> simp [pick,e,f,g]

theorem extract_sum {A : Type} (n u v j : ℕ) (s : Finset A) (f : A → Samples) :
    extract n u v j (fun a b i => ∑ x ∈ s, f x a b i) =
      ∑ x ∈ s, extract n u v j (f x) := by
  unfold extract
  simp_rw [distribute]

variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Request (V : Type) := Decisions (V × Bool)

def marks (p : Request V) (b : Bool) : Finset (V × Bool) :=
  ((p.filter fun q => decide (q.2 = b)).map Prod.fst).toFinset

omit [Fintype V] in
theorem mem_marks {p : Request V} {b : Bool} {q : V × Bool} :
    q ∈ marks p b ↔ (q,b) ∈ p := by
  simp only [marks,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,c⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨(q,b),⟨h,rfl⟩,rfl⟩

def vacant (A : Finset (V × Bool)) (S : SignedDecisions.Selection V) :=
  (A.filter fun q => bit q S = false).card

theorem vacant_iff (p : Request V) (S : SignedDecisions.Selection V) :
    vacant (marks p false) S = (marks p false).card ∧ vacant (marks p true) S = 0 ↔
      accepts bit p S := by
  let free := fun q => bit q S = false
  constructor
  · rintro ⟨a,b⟩ ⟨q,c⟩ h
    cases c with
    | false =>
      have eq : (marks p false).filter free = marks p false :=
        eq_of_subset_of_card_le (filter_subset _ _) a.ge
      have m : q ∈ marks p false := mem_marks.mpr h
      rw [← eq] at m
      exact (mem_filter.mp m).2
    | true =>
      have eq : (marks p true).filter free = ∅ := card_eq_zero.mp b
      change bit q S = true
      cases e : bit q S with
      | true => rfl
      | false =>
        have m : q ∈ (marks p true).filter free := mem_filter.mpr ⟨mem_marks.mpr h,e⟩
        rw [eq] at m
        exact (notMem_empty _ m).elim
  · intro h
    constructor
    · have eq : (marks p false).filter free = marks p false := by
        ext q
        exact ⟨fun m => (mem_filter.mp m).1,
          fun m => mem_filter.mpr ⟨m,h _ (mem_marks.mp m)⟩⟩
      exact congrArg Finset.card eq
    · unfold vacant
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro q m
      obtain ⟨hq,e⟩ := mem_filter.mp m
      have on : bit q S = true := h _ (mem_marks.mp hq)
      exact Bool.noConfusion (e.symm.trans on)

open scoped Classical

/-- Required input identity for a family of augmented evaluations.
Here a and b count copies of the two marked kinds, and i names z. -/
def Expansion (s : Finset (SignedDecisions.Selection V)) (p : Request V) (H : Samples) :=
  ∀ a b i, H a b i = ∑ S ∈ s,
    monomial (cardRel S) (vacant (marks p false) S) (vacant (marks p true) S) a b i

theorem conditioned {s : Finset (SignedDecisions.Selection V)} {p : Request V} {H : Samples}
    (h : Expansion s p H) {n : ℕ} (bound : ∀ S ∈ s, cardRel S ≤ n) (j : ℕ) :
    extract n (marks p false).card (marks p true).card j H =
      ((fiber bit (s.filter fun S => cardRel S = j) p).card : ℚ) := by
  let f := fun S : SignedDecisions.Selection V =>
    monomial (cardRel S) (vacant (marks p false) S) (vacant (marks p true) S)
  have eq : H = fun a b i => ∑ S ∈ s, f S a b i :=
    funext fun a => funext fun b => funext fun i => h a b i
  rw [eq,extract_sum]
  calc
    _ = ∑ S ∈ s, if cardRel S = j ∧ accepts bit p S then (1 : ℚ) else 0 := by
      apply sum_congr rfl
      intro S hS
      have ha : vacant (marks p false) S ≤ (marks p false).card := card_filter_le _ _
      have hb : vacant (marks p true) S ≤ (marks p true).card := card_filter_le _ _
      unfold f
      simp only [extract_one j (bound S hS) ha hb,vacant_iff]
    _ = _ := by
      rw [sum_boole]
      apply congrArg (fun m : ℕ => (m : ℚ))
      apply congrArg Finset.card
      ext S
      simp only [mem_fiber,mem_filter,and_assoc]

end HasseJump.Clique.Slots
