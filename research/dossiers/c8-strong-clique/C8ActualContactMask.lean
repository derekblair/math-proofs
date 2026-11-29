import C8GenericPorts

namespace C8Skeleton.ContactMask

open Finset
open C8Skeleton.Ports
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V) :
    Finset (Fin (2*k)) :=
  univ.filter fun i => G.Adj (c i) x

@[simp] theorem mem_contacts [DecidableRel G.Adj] (c : Fin (2*k) ↪ V) (x : V)
    (i : Fin (2*k)) : i ∈ contacts G c x ↔ G.Adj (c i) x := by
  simp [contacts]

theorem true_subset [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (sub : H ≤ G) : contacts H c x ⊆ contacts G c x := by
  intro i hi
  apply (mem_contacts c x i).2
  exact sub ((mem_contacts c x i).1 hi)

theorem contact_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) {Δ : ℕ} (cap : G.degree x ≤ Δ) : (contacts G c x).card ≤ Δ := by
  classical
  have incl : (contacts G c x).map c ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi).symm
  have h := card_le_card incl
  rw [card_map] at h
  exact h.trans cap

theorem internal_strict_cap [Fintype V] [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (x : V) (off : ∀ i, x ≠ c i) {i : Fin (2*k)} (hi : i ∈ contacts G c x)
    {Δ : ℕ} (cap : G.degree (c i) ≤ Δ) :
    (univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j)).card < Δ := by
  classical
  let N := ((univ.filter fun j : Fin (2*k) => G.Adj (c i) (c j))).map c
  have fresh : x ∉ N := by
    intro hx
    obtain ⟨j,_,ej⟩ := mem_map.mp hx
    exact off j ej.symm
  have incl : insert x N ⊆ G.neighborFinset (c i) := by
    intro y hy
    rcases mem_insert.mp hy with e | hh
    · rw [e]
      exact (G.mem_neighborFinset _ _).2 ((mem_contacts c x i).1 hi)
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact (G.mem_neighborFinset _ _).2 (mem_filter.mp hj).2
  have h := card_le_card incl
  rw [card_insert_of_notMem fresh] at h
  dsimp [N] at h
  rw [card_map] at h
  have h' := h.trans cap
  omega

theorem missing_requires_contact [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (pairs : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (strong : StrongEdges G H) {i : Fin (2*k)} (hi : i ∈ contacts H c x)
    (j : Fin k) (missing : rootHits g i j = false) :
    pairEnd j false ∈ contacts G c x ∨ pairEnd j true ∈ contacts G c x := by
  have no₁ : i ≠ pairEnd j false := by intro e; simp [rootHits,e] at missing
  have no₂ : i ≠ pairEnd j true := by intro e; simp [rootHits,e] at missing
  have na₁ : ¬ G.Adj (c i) (c (pairEnd j false)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  have na₂ : ¬ G.Adj (c i) (c (pairEnd j true)) := by
    intro h
    simp [rootHits,(amb _ _).2 h] at missing
  rcases strong ((mem_contacts c x i).1 hi) (pairs j) with e | e | e | e | e | e | e | e
  · exact (no₁ (c.injective e)).elim
  · exact (no₂ (c.injective e)).elim
  · exact (off _ e).elim
  · exact (off _ e).elim
  · exact (na₁ e).elim
  · exact (na₂ e).elim
  · exact Or.inl ((mem_contacts c x _).2 e.symm)
  · exact Or.inr ((mem_contacts c x _).2 e.symm)

theorem no_obstructing_pair [DecidableRel G.Adj]
    {g : Graph} (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    {a b : Fin (2*k)} (ha : a ∈ contacts G c x) (hb : b ∈ contacts G c x) (w : Nat) :
    cycleWitness (oneOutsideGraph g a b) w = false := by
  cases e : cycleWitness (oneOutsideGraph g a b) w
  · rfl
  · exact (free (obstruction_gives_cycle c x off len amb zero a b
      ((mem_contacts c x a).1 ha).symm ((mem_contacts c x b).1 hb).symm w e)).elim

#print axioms true_subset
#print axioms contact_cap
#print axioms internal_strict_cap
#print axioms missing_requires_contact
#print axioms no_obstructing_pair
end C8Skeleton.ContactMask
