import C8ActualContactMask
import C8PointwiseChartBounds

namespace C8Skeleton.ContactMask

open Finset
open Ports

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def potential (g : Graph) (s : Finset (Fin (2*k))) : Finset (Fin (2*k)) :=
  s.filter fun i => ∀ q : Fin k, rootHits g i q = true ∨
    pairEnd q false ∈ s ∨ pairEnd q true ∈ s

def noSelectedPath (paths : List (ContactPath k)) (s : Finset (Fin (2*k))) : Bool :=
  !paths.any (fun p => decide (p.left ∈ s ∧ p.right ∈ s))

def maskPossible (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Prop :=
  s.card ≤ Δ ∧ (∀ i ∈ s, rowCount g i < Δ) ∧ noSelectedPath paths s = true

instance maskPossibleDecidable (g : Graph) (Δ : Nat) (paths : List (ContactPath k))
    (s : Finset (Fin (2*k))) : Decidable (maskPossible g Δ paths s) := by
  unfold maskPossible
  infer_instance

theorem actual_subset_potential [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H) :
    contacts H c x ⊆ potential g (contacts G c x) := by
  intro i hi
  refine mem_filter.mpr ⟨true_subset c x sub hi, ?_⟩
  intro q
  cases h : rootHits g i q
  · exact Or.inr (missing_requires_contact c x off amb hpair strong hi q h)
  · exact Or.inl rfl

theorem actual_mask_possible [Fintype V] [DecidableRel G.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true) :
    maskPossible g Δ paths (contacts G c x) := by
  refine ⟨contact_cap c x (cap x), ?_, ?_⟩
  · intro i hi
    rw [← rowCount_chart c amb]
    exact internal_strict_cap c x off hi (cap (c i))
  · unfold noSelectedPath
    cases h : paths.any (fun p => decide (p.left ∈ contacts G c x ∧ p.right ∈ contacts G c x))
    · rfl
    · obtain ⟨p, hp, yes⟩ := List.any_eq_true.mp h
      obtain ⟨a,b⟩ := of_decide_eq_true yes
      have no := no_obstructing_pair c x off len amb zero free a b p.cycle
      rw [sound p hp] at no
      contradiction

theorem actual_mask_in_bank [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (bank : List (Finset (Fin (2*k))))
    (complete : ∀ s, maskPossible g Δ paths s → (potential g s).Nonempty → s ∈ bank)
    (used : (contacts H c x).Nonempty) :
    contacts G c x ∈ bank := by
  apply complete _ (actual_mask_possible g c x off len amb zero free Δ cap paths sound)
  obtain ⟨i,hi⟩ := used
  exact ⟨i, actual_subset_potential g c x off amb hpair sub strong hi⟩

#print axioms actual_subset_potential
#print axioms actual_mask_possible
#print axioms actual_mask_in_bank
end C8Skeleton.ContactMask
