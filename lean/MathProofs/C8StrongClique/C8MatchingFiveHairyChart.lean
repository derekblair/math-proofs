import MathProofs.C8StrongClique.C8GenericPorts
import MathProofs.C8StrongClique.C8HairyFive
import MathProofs.C8StrongClique.C8MatchingFiveAtlasPilot
import MathProofs.C8StrongClique.Profile

namespace C8Skeleton.ContactMask
open Ports
open Finset

theorem row0_hairy_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj supportBank5[0]! i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 6 ≤ Δ) :
    H.edgeFinset.card ≤ capTarget Δ := by
  let L (b : Bool) : Fin 5 ↪ V := ⟨fun q => c (pairEnd q b), by
    intro a d h
    have eq := congrArg Fin.val (c.injective h)
    change 2*a.val+b.toNat = 2*d.val+b.toNat at eq
    exact Fin.ext (by omega)⟩
  have sep (a b : Fin 5) : L false a ≠ L true b := by
    intro h
    have eq := congrArg Fin.val (c.injective h)
    change 2*a.val+0 = 2*b.val+1 at eq
    omega
  have clique (a b : Fin 5) (hne : a ≠ b) : G.Adj (L false a) (L false b) := by
    have all : ∀ i j : Fin 5, i ≠ j →
        adj supportBank5[0]! (pairEnd i false).val (pairEnd j false).val = true := by
      decide +kernel
    exact (amb _ _).1 (all a b hne)
  have noCross (a b : Fin 5) (hne : a ≠ b) : ¬ G.Adj (L true a) (L false b) := by
    have all : ∀ i j : Fin 5, i ≠ j →
        adj supportBank5[0]! (pairEnd i true).val (pairEnd j false).val = false := by
      decide +kernel
    intro h
    have e := (amb _ _).2 h
    rw [all a b hne] at e
    contradiction
  have noLeaves (a b : Fin 5) : ¬ G.Adj (L true a) (L true b) := by
    have all : ∀ i j : Fin 5,
        adj supportBank5[0]! (pairEnd i true).val (pairEnd j true).val = false := by
      decide +kernel
    intro h
    have e := (amb _ _).2 h
    rw [all a b] at e
    contradiction
  have classify (x : V) (hx : x ∈ Set.range c) :
      Hairy5Rigid.Core (L false) x ∨ Hairy5Rigid.Core (L true) x := by
    obtain ⟨t,rfl⟩ := hx
    have all : ∀ t : Fin 10, (∃ i : Fin 5, t = pairEnd i false) ∨
        (∃ i : Fin 5, t = pairEnd i true) := by decide +kernel
    rcases all t with ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl ⟨i,congrArg c h⟩
    · exact Or.inr ⟨i,congrArg c h⟩
  have stock := Hairy5Rigid.edge_count V G H (L false) (L true) Δ sub sep clique
    hpair noCross noLeaves free strong (fun i => cap (L false i)) (by omega) (by
      intro x y edge
      rcases cover edge with hx | hy
      · rcases classify x hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases classify y hy with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  unfold capTarget
  split <;> omega

end C8Skeleton.ContactMask
