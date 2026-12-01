import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace EGTerminalNine

abbrev Vertex := Fin 18

inductive Case where
  | unglued
  | glued (left : Fin 4) (right : Fin 2) (flip : Bool)

def facialWords : List (List Vertex) :=
  [[0,1,11,10,9,8,7,6,5], [1,2,11], [2,3,14,13,10,11], [3,4,17,16,15,14]]

def closedEdges (w : List Vertex) : List (Vertex × Vertex) :=
  w.zip (w.drop 1 ++ w.take 1)

def rawEdges : List (Vertex × Vertex) := facialWords.flatMap closedEdges

def leftEdge : Fin 4 → Vertex × Vertex
  | 0 => (9,8) | 1 => (8,7) | 2 => (7,6) | 3 => (6,5)

def rightEdge : Fin 2 → Vertex × Vertex
  | 0 => (17,16) | 1 => (16,15)

def representative : Case → Vertex → Vertex
  | .unglued, v => v
  | .glued i j f, v =>
    let a := leftEdge i
    let b := rightEdge j
    if v = b.1 then (if f then a.2 else a.1)
    else if v = b.2 then (if f then a.1 else a.2)
    else v

def adj (c : Case) (x y : Vertex) : Prop :=
  rawEdges.any (fun e =>
    let a := representative c e.1
    let b := representative c e.2
    ((a == x) && (b == y)) || ((a == y) && (b == x))) = true

instance (c : Case) (x y : Vertex) : Decidable (adj c x y) :=
  inferInstanceAs (Decidable (_ = true))

def witness : Case → List Vertex
  | .unglued => [0, 1, 2, 3, 4, 17, 16, 15, 14, 13, 10, 9, 8, 7, 6, 5]
  | .glued 0 0 false => [2, 3, 14, 15, 8, 9, 10, 11]
  | .glued 0 0 true => [1, 2, 3, 4, 8, 9, 10, 11]
  | .glued 0 1 false => [1, 2, 3, 4, 17, 9, 10, 11]
  | .glued 0 1 true => [2, 3, 4, 17, 8, 9, 10, 11]
  | .glued 1 0 false => [1, 2, 3, 4, 8, 9, 10, 11]
  | .glued 1 0 true => [0, 1, 2, 3, 4, 7, 6, 5]
  | .glued 1 1 false => [0, 1, 2, 3, 14, 7, 6, 5]
  | .glued 1 1 true => [1, 2, 3, 14, 8, 9, 10, 11]
  | .glued 2 0 false => [0, 1, 2, 3, 4, 7, 6, 5]
  | .glued 2 0 true => [0, 1, 11, 2, 3, 4, 6, 5]
  | .glued 2 1 false => [0, 1, 11, 2, 3, 14, 6, 5]
  | .glued 2 1 true => [0, 1, 2, 3, 4, 17, 6, 5]
  | .glued 3 0 false => [0, 1, 11, 2, 3, 4, 6, 5]
  | .glued 3 0 true => [0, 1, 2, 3, 14, 15, 6, 5]
  | .glued 3 1 false => [0, 1, 2, 3, 4, 17, 6, 5]
  | .glued 3 1 true => [0, 1, 11, 2, 3, 4, 17, 5]

def target : Case → ℕ
  | .unglued => 16
  | .glued .. => 8

def SimpleCyclic {α : Type*} (A : α → α → Prop) (w : List α) (n : ℕ) : Prop :=
  w.length = n ∧ w.Nodup ∧ (w ++ w.take 1).IsChain A

theorem witness_verified (c : Case) :
    SimpleCyclic (adj c) (witness c) (target c) ∧
      (witness c).all (fun x => representative c x == x) = true := by
  unfold SimpleCyclic
  cases c with
  | unglued => decide +kernel
  | glued i j f => fin_cases i <;> fin_cases j <;> cases f <;> decide +kernel

/-- Any realization of these exact raw labels and identifications in a
simple graph inherits the corresponding explicit simple cycle word.
Only the supplied raw edges, exact equality fibers, and symmetry are used. -/
theorem realize {V : Type*} (G : SimpleGraph V) (c : Case) (f : Vertex → V)
    (edge : ∀ e ∈ rawEdges, G.Adj (f e.1) (f e.2))
    (fibers : ∀ a b, f a = f b ↔ representative c a = representative c b) :
    SimpleCyclic G.Adj ((witness c).map f) (target c) := by
  obtain ⟨⟨hlen,hnodup,hchain⟩,hfixed⟩ := witness_verified c
  have hfix : ∀ x ∈ witness c, representative c x = x := by
    simpa only [List.all_eq_true, beq_iff_eq] using hfixed
  refine ⟨by simpa using hlen, hnodup.map_on (fun a ha b hb he => ?_), ?_⟩
  · have hf := (fibers a b).mp he
    simpa only [hfix a ha,hfix b hb] using hf
  · rw [← List.map_take, ← List.map_append, List.isChain_map]
    apply hchain.imp
    intro x y h
    obtain ⟨e,he,ha⟩ := List.any_eq_true.mp h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
    have hx (a b : Vertex) (h : representative c a = b) : f a = f b := by
      apply (fibers a b).mpr
      rw [h]
      have hh : representative c (representative c a) = representative c a := by
        cases c with
        | unglued => rfl
        | glued i j t =>
          fin_cases i <;> fin_cases j <;> cases t <;> fin_cases a <;> decide +kernel
      rw [h] at hh
      exact hh.symm
    rcases ha with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simpa only [hx _ _ h₁,hx _ _ h₂] using edge e he
    · simpa only [hx _ _ h₁,hx _ _ h₂] using (edge e he).symm

theorem realize_power_two {V : Type*} (G : SimpleGraph V) (c : Case) (f : Vertex → V)
    (edge : ∀ e ∈ rawEdges, G.Adj (f e.1) (f e.2))
    (fibers : ∀ a b, f a = f b ↔ representative c a = representative c b) :
    (∃ w : List V, SimpleCyclic G.Adj w 8) ∨
      (∃ w : List V, SimpleCyclic G.Adj w 16) := by
  have h := realize G c f edge fibers
  cases c with
  | unglued => exact Or.inr ⟨_,h⟩
  | glued i j flip => exact Or.inl ⟨_,h⟩

end EGTerminalNine
