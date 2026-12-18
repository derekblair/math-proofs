import Mathlib.Data.Finset.Card

namespace SumnerMedian

variable {V : Type*} [DecidableEq V]

theorem available (pool used : Finset V) (n : ℕ)
    (h : used.card + n ≤ pool.card) : n ≤ (pool \ used).card := by
  rw [Finset.card_sdiff]
  have hs : (used ∩ pool).card ≤ used.card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

structure Job (V : Type*) where
  pool : Finset V
  need : ℕ
  size : ℕ
  Good : Finset V → Prop

variable (V)

def Budget (used : ℕ) : List (Job V) → Prop
  | [] => True
  | j :: js => used + j.need ≤ j.pool.card ∧ Budget (used + j.size) js

variable {V}

def Fits (j : Job V) : Prop :=
  ∀ q : Finset V, q ⊆ j.pool → j.need ≤ q.card →
    ∃ chosen : Finset V, chosen ⊆ q ∧ chosen.card = j.size ∧ j.Good chosen

inductive Batch : Finset V → List (Job V) → Prop
  | nil (used) : Batch used []
  | cons {used j js} (chosen : Finset V) :
      chosen ⊆ j.pool \ used → chosen.card = j.size → j.Good chosen →
      Batch (used ∪ chosen) js → Batch used (j :: js)

theorem allocate (js : List (Job V)) (used : Finset V)
    (budget : Budget V used.card js) (fits : ∀ j ∈ js, Fits j) : Batch used js := by
  induction js generalizing used with
  | nil => exact .nil used
  | cons j js ih =>
    rcases budget with ⟨head, tail⟩
    obtain ⟨chosen, hsub, hsize, hgood⟩ :=
      fits j (List.mem_cons_self ..) (j.pool \ used) Finset.sdiff_subset
        (available j.pool used j.need head)
    have hd : Disjoint used chosen := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_sdiff.mp (hsub hv')).2 hv
    have hcard : (used ∪ chosen).card = used.card + j.size := by
      rw [Finset.card_union_of_disjoint hd, hsize]
    refine .cons chosen hsub hsize hgood (ih (used ∪ chosen) ?_ ?_)
    · rwa [hcard]
    · intro k hk
      exact fits k (List.mem_cons_of_mem j hk)

#print axioms available
#print axioms allocate
end SumnerMedian
