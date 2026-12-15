import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Choose.Basic

/-! Labelled words on a compulsory core with optional maximal elements.
The universal finite list enumeration below is a specification only. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [PartialOrder α]

/-- The optional labels are distinct from the core and have no successors. -/
structure Family (Q A : Finset α) : Prop where
  apart : ∀ a ∈ A, a ∉ Q
  maximal : ∀ a ∈ A, ∀ y, y ∈ Q ∨ y ∈ A → ¬ a < y

def Good (w : List α) : Prop :=
  w.Pairwise (fun x y => x ≠ y ∧ ¬ y < x)

structure Row (Q A : Finset α) (k : ℕ) (w : List α) : Prop where
  good : Good w
  core : ∀ x ∈ Q, x ∈ w
  allowed : ∀ x ∈ w, x ∈ Q ∨ x ∈ A
  size : w.length = Q.card + k

def Starts (R : Finset α) (s : List α) : Prop :=
  ∃ z ∈ R, ∃ t, s = z :: t

variable {w p s : List α} {Q A R B : Finset α} {k : ℕ}

theorem Good.nodup (h : Good w) : w.Nodup :=
  List.Pairwise.imp (fun {_ _} a => a.1) h

theorem good_append : Good (p ++ s) ↔ Good p ∧ Good s ∧
    ∀ x ∈ p, ∀ y ∈ s, x ≠ y ∧ ¬ y < x := List.pairwise_append

theorem good_cons {x : α} : Good (x :: s) ↔
    (∀ y ∈ s, x ≠ y ∧ ¬ y < x) ∧ Good s := List.pairwise_cons

omit [PartialOrder α] in
theorem Starts.mem (h : Starts R s) : ∃ z ∈ R, z ∈ s := by
  obtain ⟨z,hz,t,rfl⟩ := h
  exact ⟨z,hz,by simp⟩

theorem Family.restrict (h : Family Q A) (hr : R ⊆ Q) (hb : B ⊆ A) :
    Family R B :=
  ⟨fun a ha hq => h.apart a (hb ha) (hr hq),
    fun a ha y hy => h.maximal a (hb ha) y (hy.imp (fun e => hr e) (fun e => hb e))⟩

variable [DecidableEq α]

theorem Row.bound (h : Row Q A k w) : k ≤ A.card := by
  have hs : w.toFinset ⊆ Q ∪ A := by
    intro x hx
    exact mem_union.mpr (h.allowed x (List.mem_toFinset.mp hx))
  have hc := (card_le_card hs).trans (card_union_le Q A)
  rw [List.toFinset_card_of_nodup h.good.nodup, h.size] at hc
  omega

theorem Row.card_unused (h : Row Q A k w) (ha : Family Q A) :
    (A \ w.toFinset).card = A.card - k := by
  have he : A ∪ w.toFinset = A ∪ Q := by
    ext x
    simp only [mem_union, List.mem_toFinset]
    exact ⟨fun e => e.elim Or.inl (fun e' => (h.allowed x e').symm),
      fun e => e.imp id (h.core x)⟩
  have hd : Disjoint A Q := disjoint_left.mpr (fun a ha' => ha.apart a ha')
  have e := card_sdiff_add_card A w.toFinset
  rw [he, card_union_of_disjoint hd, List.toFinset_card_of_nodup h.good.nodup, h.size] at e
  omega

/-- Each permutation of a finite label set, once. -/
noncomputable def arrangements (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

omit [PartialOrder α] in
theorem mem_arrangements {S : Finset α} :
    w ∈ arrangements S ↔ w.Nodup ∧ w.toFinset = S := by
  simp only [arrangements, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList,
      (List.toFinset_eq_of_perm _ _ h).trans S.toList_toFinset⟩
  · rintro ⟨hn,he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn S.nodup_toList
      (he.trans S.toList_toFinset.symm)

omit [PartialOrder α] in
theorem card_arrangements (S : Finset α) :
    (arrangements S).card = S.card.factorial := by
  unfold arrangements
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

noncomputable def words (Q A : Finset α) (k : ℕ) : Finset (List α) := by
  classical
  exact ((Q ∪ A).powerset.biUnion arrangements).filter (Row Q A k)

@[simp] theorem mem_words : w ∈ words Q A k ↔ Row Q A k w := by
  classical
  rw [words, mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  refine mem_biUnion.mpr ⟨w.toFinset, mem_powerset.mpr ?_, mem_arrangements.mpr
    ⟨h.good.nodup,rfl⟩⟩
  intro x hx
  exact mem_union.mpr (h.allowed x (List.mem_toFinset.mp hx))

noncomputable def countRow (Q A : Finset α) (k : ℕ) : ℕ := (words Q A k).card

theorem countRow_zero (h : A.card < k) : countRow Q A k = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun _ hw => h.not_ge (mem_words.mp hw).bound

theorem countRow_emptyCore (ha : Family ∅ A) (k : ℕ) :
    countRow ∅ A k = A.card.choose k * k.factorial := by
  classical
  have he : words ∅ A k = (A.powersetCard k).biUnion arrangements := by
    ext w
    rw [mem_words, mem_biUnion]
    constructor
    · intro h
      refine ⟨w.toFinset, mem_powersetCard.mpr ⟨?_,?_⟩,
        mem_arrangements.mpr ⟨h.good.nodup,rfl⟩⟩
      · intro x hx
        simpa using h.allowed x (List.mem_toFinset.mp hx)
      · rw [List.toFinset_card_of_nodup h.good.nodup, h.size]
        simp
    · rintro ⟨S,hS,hw⟩
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
      obtain ⟨hn,he⟩ := mem_arrangements.mp hw
      subst S
      have al : ∀ x ∈ w, x ∈ A := fun _ hx => hs (List.mem_toFinset.mpr hx)
      refine ⟨?_, by simp, fun x hx => .inr (al x hx), ?_⟩
      · exact List.Pairwise.imp_of_mem
          (fun {x y} hx hy hne => ⟨hne,ha.maximal y (al y hy) x (.inr (al x hx))⟩) hn
      · simpa [List.toFinset_card_of_nodup hn] using hk
  unfold countRow
  rw [he, card_biUnion, sum_const_nat (m := k.factorial), card_powersetCard]
  · intro S hS
    rw [card_arrangements, (mem_powersetCard.mp hS).2]
  · intro S _ T _ h
    exact disjoint_left.mpr fun _ hs ht =>
      h ((mem_arrangements.mp hs).2.symm.trans (mem_arrangements.mp ht).2)

end PolyspacePoset
