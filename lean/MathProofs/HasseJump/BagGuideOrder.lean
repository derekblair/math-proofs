import MathProofs.HasseJump.BagGuideGrow
import MathProofs.HasseJump.BagGuideRecover
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Lex

/-! # Deterministic choices for guide calls

Pad by increasing name, list each residual component once and select a
witness by the lexicographic order of its two sorted lists of names.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n t : ℕ} {U B : Area n} {F : Finset (Area n × Area n)}

def padMarks (U B : Area n) (t : ℕ) : Area n :=
  B ∪ (((U \ B).sort (· ≤ ·)).take (4*t+1-B.card)).toFinset

theorem padMarks_spec (sub : B ⊆ U) (size : B.card ≤ 4*t) (room : 4*t+1 ≤ U.card) :
    B ⊆ padMarks U B t ∧ padMarks U B t ⊆ U ∧ (padMarks U B t).card = 4*t+1 := by
  let T := (((U \ B).sort (· ≤ ·)).take (4*t+1-B.card)).toFinset
  have inside : T ⊆ U \ B := fun _ h =>
    (mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp h))
  refine ⟨subset_union_left, union_subset sub (inside.trans sdiff_subset), ?_⟩
  have apart : Disjoint B T := (sdiff_disjoint.mono_left inside).symm
  have count : T.card = 4*t+1-B.card := by
    have diff : 4*t+1-B.card ≤ U.card-B.card := Nat.sub_le_sub_right room _
    unfold T
    rw [List.toFinset_card_of_nodup
        (((U \ B).sort_nodup (· ≤ ·)).sublist (List.take_sublist (4*t+1-B.card) _)),
      List.length_take, length_sort, card_sdiff_of_subset sub, min_eq_left diff]
  change (B ∪ T).card = _
  rw [card_union_of_disjoint apart, count]
  omega

/-- Growth for `n` steps exhausts the component at each undeleted name.
Repeated occurrences of the same component give just one child. -/
def parts (G : Fin n → Fin n → Bool) (U S : Area n) : List (Area n) :=
  (((U \ S).sort (· ≤ ·)).map fun v => growFrom G S v n).dedup

theorem parts_nodup (G : Fin n → Fin n → Bool) (U S : Area n) : (parts G U S).Nodup :=
  List.nodup_dedup _

theorem parts_eq (G : Fin n → Fin n → Bool) (U S : Area n) :
    (parts G U S).toFinset = residual G U S := by
  ext E
  simp only [parts, List.mem_toFinset, List.mem_dedup, List.mem_map, mem_sort,
    residual, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (growFrom_eq_sideOf (G := G) (mem_sdiff.mp hv).2).symm⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨v, hv, growFrom_eq_sideOf (G := G) (mem_sdiff.mp hv).2⟩

def pairKey (q : Area n × Area n) : List (List (Fin n)) :=
  [q.1.sort (· ≤ ·), q.2.sort (· ≤ ·)]

def readPair : List (List (Fin n)) → Area n × Area n
  | [A, B] => (A.toFinset, B.toFinset)
  | _ => (∅, ∅)

theorem readPair_key (q : Area n × Area n) : readPair (pairKey q) = q := by
  simp [readPair, pairKey]

def pickPair (F : Finset (Area n × Area n)) : Option (Area n × Area n) :=
  if h : F.Nonempty then some (readPair ((F.image pairKey).min' (h.image pairKey)))
  else none

theorem pickPair_some {q : Area n × Area n} (e : pickPair F = some q) : q ∈ F := by
  by_cases h : F.Nonempty
  · rw [pickPair, dite_eq_left h] at e
    obtain ⟨p, hp, eq⟩ := mem_image.mp ((F.image pairKey).min'_mem (h.image pairKey))
    rw [← eq, readPair_key] at e
    exact (Option.some.inj e) ▸ hp
  simp [pickPair, h] at e

theorem pickPair_none : pickPair F = none ↔ ¬ F.Nonempty := by
  by_cases h : F.Nonempty <;> simp [pickPair, h]

end HasseJump.Frontier.Detour.Guide
