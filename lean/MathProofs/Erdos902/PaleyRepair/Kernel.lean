import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Kernel-friendly combinators

The finite checks in this development are evaluated by the Lean kernel (`decide +kernel`).
Definitions by structural recursion compile to `brecOn`, which the kernel reduces slowly
and with a large reduction cache, so the checkers below are written directly with the
recursors `List.rec` and `Nat.rec`. Each combinator comes with an equation lemma (`rfl`)
and a characterization theorem, so that proofs never need to look at the recursors.

* `allL P l`: `P` holds on every element of `l`.
* `allSubF f P k acc l`: for every sublist `s` of `l` of length `k`,
  `P (s.foldl f acc)` holds.

Also: bit lemmas for folded masks, and the fact that a sorted finite set of naturals
below `n` is a sublist of `List.range n`.
-/

namespace PaleyRepair

open List

/-! ### `allL` -/

/-- `allL P l = true` iff `P x = true` for every `x ∈ l` (kernel-friendly). -/
noncomputable def allL {α : Type*} (P : α → Bool) (l : List α) : Bool :=
  List.rec true (fun x _ ih => P x && ih) l

@[simp] theorem allL_nil {α : Type*} (P : α → Bool) : allL P [] = true := rfl

@[simp] theorem allL_cons {α : Type*} (P : α → Bool) (x : α) (l : List α) :
    allL P (x :: l) = (P x && allL P l) := rfl

theorem allL_iff {α : Type*} (P : α → Bool) (l : List α) :
    allL P l = true ↔ ∀ x ∈ l, P x = true := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem allL_range {P : ℕ → Bool} {n : ℕ} (h : allL P (List.range n) = true) :
    ∀ i < n, P i = true :=
  fun i hi => (allL_iff P _).1 h i (List.mem_range.2 hi)

/-! ### `allSubF` -/

/-- `allSubF f P k acc l = true` iff `P (s.foldl f acc) = true` for every sublist `s` of `l`
of length `k` (kernel-friendly; see `allSubF_iff`). -/
noncomputable def allSubF {α β : Type*} (f : β → α → β) (P : β → Bool) (k : ℕ) :
    β → List α → Bool :=
  Nat.rec (motive := fun _ => β → List α → Bool) (fun acc _ => P acc)
    (fun _ ih acc l => List.rec (motive := fun _ => Bool) true
      (fun a r ihl => ih (f acc a) r && ihl) l) k

theorem allSubF_zero {α β : Type*} (f : β → α → β) (P : β → Bool) (acc : β) (l : List α) :
    allSubF f P 0 acc l = P acc := rfl

theorem allSubF_succ_nil {α β : Type*} (f : β → α → β) (P : β → Bool) (k : ℕ) (acc : β) :
    allSubF f P (k + 1) acc ([] : List α) = true := rfl

theorem allSubF_succ_cons {α β : Type*} (f : β → α → β) (P : β → Bool) (k : ℕ) (acc : β)
    (a : α) (r : List α) :
    allSubF f P (k + 1) acc (a :: r) = (allSubF f P k (f acc a) r && allSubF f P (k + 1) acc r) :=
  rfl

theorem allSubF_iff {α β : Type*} (f : β → α → β) (P : β → Bool) (k : ℕ) (acc : β)
    (l : List α) :
    allSubF f P k acc l = true ↔ ∀ s, s <+ l → s.length = k → P (s.foldl f acc) = true := by
  induction k generalizing acc l with
  | zero =>
    rw [allSubF_zero]
    constructor
    · intro h s _ hs
      rw [List.length_eq_zero_iff.1 hs]
      simpa using h
    · intro h
      simpa using h [] (List.nil_sublist l) rfl
  | succ k ih =>
    induction l with
    | nil =>
      simp only [allSubF_succ_nil, true_iff]
      intro s hs hlen
      rw [List.sublist_nil.1 hs] at hlen
      simp at hlen
    | cons a r ihl =>
      rw [allSubF_succ_cons, Bool.and_eq_true, ih, ihl]
      constructor
      · rintro ⟨h1, h2⟩ s hs hlen
        rcases List.sublist_cons_iff.1 hs with hs | ⟨s', rfl, hs'⟩
        · exact h2 s hs hlen
        · simp only [List.foldl_cons]
          exact h1 s' hs' (by simpa using hlen)
      · intro h
        refine ⟨fun s hs hlen => ?_, fun s hs hlen => h s (hs.cons a) hlen⟩
        have := h (a :: s) (hs.cons_cons a) (by simp [hlen])
        simpa using this

/-- Split an `allSubF` check by the first element of the sublist; this lets the kernel check
the pieces as separate declarations, which bounds its reduction cache. -/
theorem allSubF_succ_iff_getD {α β : Type*} (f : β → α → β) (P : β → Bool) (k : ℕ) (acc : β)
    (l : List α) (d : α) :
    allSubF f P (k + 1) acc l = true ↔
      ∀ i < l.length, allSubF f P k (f acc (l.getD i d)) (l.drop (i + 1)) = true := by
  induction l with
  | nil => simp [allSubF_succ_nil]
  | cons a r ih =>
    rw [allSubF_succ_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa using hr i (by simpa using hi)
    · intro h
      exact ⟨by simpa using h 0 (by simp), fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

theorem allL_range'_of {P : ℕ → Bool} {s n : ℕ} (h : allL P (List.range' s n) = true) {i : ℕ}
    (h₁ : s ≤ i) (h₂ : i < s + n) : P i = true :=
  (allL_iff P _).1 h i (List.mem_range'_1.2 ⟨h₁, h₂⟩)

/-! ### Bits -/

theorem testBit_foldl_and (l : List ℕ) (acc w : ℕ) :
    (l.foldl (· &&& ·) acc).testBit w = (acc.testBit w && l.all fun m => m.testBit w) := by
  induction l generalizing acc with
  | nil => simp
  | cons m l ih => simp [ih, Nat.testBit_and, Bool.and_assoc]

/-- A nonzero natural number has a set bit. -/
theorem exists_testBit_of_ne_zero' {x : ℕ} (h : x ≠ 0) : ∃ i, x.testBit i = true :=
  Nat.exists_testBit_of_ne_zero h

/-! ### Sorted finite sets of naturals -/

/-- The increasing enumeration of a finite set of naturals below `n` is a sublist of
`List.range n`. -/
theorem sort_sublist_range {s : Finset ℕ} {n : ℕ} (hs : ∀ x ∈ s, x < n) :
    s.sort (· ≤ ·) <+ List.range n := by
  apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
  · exact (Finset.sort_nodup s _).subperm
      (fun x hx => List.mem_range.2 (hs x ((Finset.mem_sort _).1 hx)))
  · exact Finset.pairwise_sort s _
  · exact List.pairwise_lt_range.imp le_of_lt

end PaleyRepair
