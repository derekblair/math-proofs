import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-!
# Uniform linear extensions

The relation is the strict part of the order. The sample space is defined by
filtering all permutations, independently of the smaller search used for examples.
All probability inequalities use counts with this common denominator.
-/

namespace MajorityChord

open Finset

variable {α : Type*} [DecidableEq α]

/-- A list with exactly one copy of every label. -/
structure Listing (L : List α) : Prop where
  nodup : L.Nodup
  full : ∀ a, a ∈ L

def Respects (r : α → α → Prop) (L : List α) : Prop :=
  ∀ a b, r a b → L.idxOf a < L.idxOf b

def Inc (r : α → α → Prop) (x y : α) : Prop :=
  x ≠ y ∧ ¬r x y ∧ ¬r y x

omit [DecidableEq α] in
theorem Inc.symm {r : α → α → Prop} {x y : α} (h : Inc r x y) : Inc r y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

def Critical (r : α → α → Prop) (x y : α) : Prop :=
  (∀ d, r d x → r d y) ∧ (∀ u, r y u → r x u)

def WidthLE2 (r : α → α → Prop) : Prop :=
  ∀ a b c, Inc r a b → Inc r a c → Inc r b c → False

def WidthLE3 (r : α → α → Prop) : Prop :=
  ∀ a b c d, Inc r a b → Inc r a c → Inc r a d → Inc r b c → Inc r b d → Inc r c d → False

def Adjacent (M : List α) (x y : α) : Prop := M.idxOf y = M.idxOf x + 1

theorem Listing.ne {L : List α} (h : Listing L) {x y : α} (hne : x ≠ y) :
    L.idxOf x ≠ L.idxOf y :=
  fun he => hne ((List.idxOf_inj (h.full x)).mp he)

theorem Listing.atIndex {L : List α} (h : Listing L) {i : ℕ} (hi : i < L.length) :
    ∃ x, L.idxOf x = i :=
  ⟨L[i], h.nodup.idxOf_getElem i hi⟩

variable [Fintype α] (r : α → α → Prop)

noncomputable def extensions : Finset (List α) := by
  classical
  exact ((univ : Finset α).toList.permutations.toFinset).filter (Respects r)

theorem mem_extensions {L : List α} :
    L ∈ extensions r ↔ Listing L ∧ Respects r L := by
  classical
  simp only [extensions, mem_filter, List.mem_toFinset, List.mem_permutations]
  apply and_congr_left
  intro _
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr (nodup_toList _), fun a => hp.mem_iff.mpr (by simp)⟩
  · intro h
    exact (List.perm_ext_iff_of_nodup h.nodup (nodup_toList _)).mpr
      (fun a => by simp [h.full a])

noncomputable def votes (x y : α) : ℕ :=
  #{L ∈ extensions r | L.idxOf x < L.idxOf y}

noncomputable def minority (x y : α) : ℕ := min (votes r x y) (votes r y x)

/-- A strict total majority order has neither ties nor directed cycles. -/
structure Majority (M : List α) : Prop extends Listing M where
  wins : ∀ x y, M.idxOf x < M.idxOf y → votes r y x < votes r x y

variable {r} {M : List α} {x y z : α}

theorem Majority.minority_eq (h : Majority r M) (hxy : M.idxOf x < M.idxOf y) :
    minority r x y = votes r y x :=
  min_eq_right (h.wins x y hxy).le

theorem minority_comm (r : α → α → Prop) (x y : α) : minority r x y = minority r y x :=
  min_comm _ _

theorem votes_add (r : α → α → Prop) (hxy : x ≠ y) :
    votes r x y + votes r y x = (extensions r).card := by
  unfold votes
  have e : {L ∈ extensions r | L.idxOf y < L.idxOf x} =
      {L ∈ extensions r | ¬L.idxOf x < L.idxOf y} := by
    ext L
    simp only [mem_filter]
    apply and_congr_right
    intro h
    have := ((mem_extensions r).mp h).1.ne hxy
    omega
  rw [e, card_filter_add_card_filter_not]

theorem votes_zero (h : r x y) : votes r y x = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro L hL
  exact not_lt_of_ge (((mem_extensions r).mp hL).2 x y h).le

theorem Majority.no_reverse (h : Majority r M) (hxy : M.idxOf x < M.idxOf y) : ¬r y x := by
  intro hyx
  have := h.wins x y hxy
  rw [votes_zero hyx] at this
  omega

theorem Majority.respects (h : Majority r M) (irr : ∀ v, ¬r v v) : Respects r M := by
  intro a b hab
  have hn := h.toListing.ne (show a ≠ b from fun e => irr b (e ▸ hab))
  exact lt_of_not_ge fun hba => h.no_reverse (by omega : M.idxOf b < M.idxOf a) hab

end MajorityChord
