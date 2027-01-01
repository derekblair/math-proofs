import MathProofs.HasseJump.BagLeafBranches
import MathProofs.HasseJump.BagLeafComplete

/-! # Finding a leaf decomposition with a required interface at its root

When no particular profile is requested the unrestricted table suffices.
The filter on its second coordinate is essential, even for an empty root.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n} {g : GuideTree n}

theorem full_branch (sym : ∀ x y, G x y = G y x) :
    (B,U) ∈ hidden G U k ↔
      ∃ g : GuideTree n, g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ g.bag = B := by
  rw [mem_hidden sym]
  constructor
  · rintro ⟨g,s,v,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨g,v.2.1,rfl,v.covers sym,s,rfl⟩
  rintro ⟨g,l,all,c,w,rfl⟩
  refine ⟨g,w,⟨all.le,l,?_⟩,Prod.ext rfl all.symm⟩
  intro x hx y e
  obtain ⟨_,hy,hit⟩ := induced_iff.mp e
  exact c x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit

theorem outputBags_hidden (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U) :
    B ∈ outputBags G U A k ↔ (B,U) ∈ hidden G U k :=
  (mem_outputBags sym sub).trans (full_branch sym).symm

def recoverAt (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) : Option (GuideTree n) :=
  let H := branches G U k
  (pickPair (H.keys.filter fun v => v.2 = U ∧ A ⊆ v.1)).map H.read

theorem recoverAt_some (sym : ∀ x y, G x y = G y x) (h : recoverAt G U A k = some g) :
    g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ A ⊆ g.bag := by
  obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m,all,sub⟩ := mem_filter.mp (pickPair_some e)
  have spec := branches_spec (U := U) (k := k) sym
  obtain ⟨w,valid,eq⟩ := spec.2 v (spec.1 ▸ m)
  rw [eq] at all sub
  exact ⟨valid.2.1,all,valid.covers sym,w,sub⟩

theorem recoverAt_exists (sym : ∀ x y, G x y = G y x) (l : g.Linked) (all : g.names = U)
    (c : g.Covers G) (w : Small k g) (a : A ⊆ g.bag) :
    ∃ t, recoverAt G U A k = some t := by
  have m := (full_branch sym).mpr ⟨g,l,all,c,w,rfl⟩
  let H := branches G U k
  have ne : (H.keys.filter fun v => v.2 = U ∧ A ⊆ v.1).Nonempty :=
    ⟨(g.bag,U),mem_filter.mpr ⟨(branches_spec sym).1.symm ▸ m,rfl,a⟩⟩
  unfold recoverAt
  cases e : pickPair (H.keys.filter fun v => v.2 = U ∧ A ⊆ v.1) with
  | none => exact (pickPair_none.mp e ne).elim
  | some v => exact ⟨H.read v,by simp only [H] at e; simp only [e,Option.map_some,H]⟩

theorem recoverAt_iff (sym : ∀ x y, G x y = G y x) :
    (∃ t, recoverAt G U A k = some t) ↔ ∃ B ∈ hidden G U k, B.2 = U ∧ A ⊆ B.1 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨l,all,c,w,a⟩ := recoverAt_some sym h
    exact ⟨(t.bag,U),(full_branch sym).mpr ⟨t,l,all,c,w,rfl⟩,rfl,a⟩
  rintro ⟨⟨B,V⟩,m,e,a⟩
  change V = U at e
  subst V
  obtain ⟨t,l,all,c,w,rfl⟩ := (full_branch sym).mp m
  exact recoverAt_exists sym l all c w a

end HasseJump.Frontier.Detour.Leaf
