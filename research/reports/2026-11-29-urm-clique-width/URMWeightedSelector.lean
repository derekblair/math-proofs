import Mathlib

namespace URMWeightedSelector
open Relation

inductive Block (k : ℕ)
  | selector (i : Fin k)
  | primary (i j : Fin k) (h : i < j)

abbrev Indices (k : ℕ) := {ij : Fin k × Fin k // ij.1 < ij.2}

inductive Arc {k : ℕ} {X : Type*} (a : Fin k → X)
    (b : Indices k → X × X) : Block k → Block k → Prop
  | left {i j h} : Arc a b (.selector i) (.primary i j h)
  | right {i j h} : Arc a b (.primary i j h) (.selector j)
  | leftBad {i j h} : (b ⟨(i,j),h⟩).1 ≠ a i →
      Arc a b (.primary i j h) (.selector i)
  | rightBad {i j h} : (b ⟨(i,j),h⟩).2 ≠ a j →
      Arc a b (.selector j) (.primary i j h)

def rank {k : ℕ} : Block k → ℕ
  | .selector i => 2 * i.val
  | .primary i j _ => i.val + j.val

def Sync {k : ℕ} {X : Type*} (a : Fin k → X) (b : Indices k → X × X) :=
  ∀ ij, (b ij).1 = a ij.val.1 ∧ (b ij).2 = a ij.val.2

theorem rankIncreases {k : ℕ} {X : Type*} {a : Fin k → X}
    {b : Indices k → X × X} (hs : Sync a b) {u v} (e : Arc a b u v) :
    rank u < rank v := by
  cases e with
  | @left i j h =>
    have hij : i.val < j.val := h
    simp [rank]
    omega
  | @right i j h =>
    have hij : i.val < j.val := h
    simp [rank]
    omega
  | @leftBad i j h bad => exact (bad (hs ⟨(i,j),h⟩).1).elim
  | @rightBad i j h bad => exact (bad (hs ⟨(i,j),h⟩).2).elim

theorem acyclic_iff_sync {k : ℕ} {X : Type*} (a : Fin k → X)
    (b : Indices k → X × X) :
    (∀ u, ¬ TransGen (Arc a b) u u) ↔ Sync a b := by
  constructor
  · intro hc ij
    obtain ⟨⟨i,j⟩,h⟩ := ij
    constructor
    · by_contra hb
      apply hc (.selector i)
      exact (TransGen.single (Arc.left (h := h))).tail (Arc.leftBad hb)
    · by_contra hb
      apply hc (.selector j)
      exact (TransGen.single (Arc.rightBad hb)).tail (Arc.right (h := h))
  · intro hs u hu
    have aux : ∀ {x y}, TransGen (Arc a b) x y → rank x < rank y := by
      intro x y hp
      induction hp with
      | single e => exact rankIncreases hs e
      | tail _ e ih => exact ih.trans (rankIncreases hs e)
    exact (lt_irrefl _) (aux hu)

/-- An assignment picks one eligible vertex per color and one admissible
input edge per color pair. The only interblock condition is acyclicity. -/
def AcyclicAssignments {k : ℕ} {X : Type*} (color : Fin k → X → Prop)
    (edge : Indices k → X → X → Prop) :=
  { ab : (Fin k → X) × (Indices k → X × X) //
    (∀ i, color i (ab.1 i)) ∧ (∀ ij, edge ij (ab.2 ij).1 (ab.2 ij).2) ∧
      ∀ u, ¬ TransGen (Arc ab.1 ab.2) u u }

def Cliques {k : ℕ} {X : Type*} (color : Fin k → X → Prop)
    (edge : Indices k → X → X → Prop) :=
  { a : Fin k → X // (∀ i, color i (a i)) ∧
    ∀ ij, edge ij (a ij.val.1) (a ij.val.2) }

def assignmentEquivClique {k : ℕ} {X : Type*} (color : Fin k → X → Prop)
    (edge : Indices k → X → X → Prop) :
    AcyclicAssignments color edge ≃ Cliques color edge where
  toFun ab := ⟨ab.val.1, ab.property.1, fun ij => by
    obtain ⟨h₁,h₂⟩ := ((acyclic_iff_sync _ _).mp ab.property.2.2) ij
    rw [← h₁, ← h₂]
    exact ab.property.2.1 ij⟩
  invFun a := ⟨(a.val, fun ij => (a.val ij.val.1, a.val ij.val.2)),
    a.property.1, a.property.2, (acyclic_iff_sync _ _).mpr (fun _ => ⟨rfl,rfl⟩)⟩
  left_inv ab := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext ij
      obtain ⟨h₁,h₂⟩ := ((acyclic_iff_sync _ _).mp ab.property.2.2) ij
      exact Prod.ext h₁.symm h₂.symm
  right_inv a := rfl

#print axioms rankIncreases
#print axioms acyclic_iff_sync
#print axioms assignmentEquivClique
end URMWeightedSelector
