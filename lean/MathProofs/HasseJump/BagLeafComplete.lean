import MathProofs.HasseJump.BagLeafNormalize
import MathProofs.HasseJump.BagSelectFromSchedule

/-! # A leaf procedure with no retained set or target supplied

Catalogue entries preserve exact root bags. In particular, when the
leaf is the whole graph its catalogue is nonempty at exactly the
feasible widths, for every choice of boundary.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {q : Shape n} {s : Target n} {g : GuideTree n}

theorem root_of_candidate (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U)
    (link : g.Linked) (all : g.names = U) (edges : g.Covers G) (sm : Small k g) :
    ∃ q s, (q,s) ∈ catalogue G U A k ∧ g.bag ∈ roots G U A k s := by
  have h : Valid G U g := by
    refine ⟨all.le,link,?_⟩
    intro x hx y e
    obtain ⟨_,hy,hit⟩ := induced_iff.mp e
    exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit
  obtain ⟨p,ne,ok,_,names,u,lab,m⟩ := normalize (A := A) sym sm h
  have eq : p.names = A := by
    change p.names = g.names ∩ A at names
    rw [names,all,inter_eq_right.mpr sub]
  have live : g.bag ∈ roots G U A k u := by
    refine mem_image.mpr ⟨row g,mem_filter.mpr ⟨?_,all⟩,rfl⟩
    exact (Expansion.refl u).full sym m
  obtain ⟨t,hit,_,same⟩ := catalogue_complete sym ne eq ok lab live
  exact ⟨p,t,hit,same.symm ▸ live⟩

def outputBags (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) :=
  (catalogue G U A k).biUnion fun p => roots G U A k p.2

theorem mem_outputBags (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U) :
    B ∈ outputBags G U A k ↔
      ∃ g : GuideTree n, g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ g.bag = B := by
  constructor
  · intro m
    obtain ⟨_,_,hit⟩ := mem_biUnion.mp m
    obtain ⟨g,⟨_,_,f⟩,l,all,c,eq⟩ := (mem_roots sym).mp hit
    exact ⟨g,l,all,c,f.small,eq⟩
  rintro ⟨g,l,all,c,w,rfl⟩
  obtain ⟨q,s,m,hit⟩ := root_of_candidate sym sub l all c w
  exact mem_biUnion.mpr ⟨(q,s),m,hit⟩

def leafTest (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) :=
  decide (catalogue G U A k ≠ ∅)

theorem leafTest_iff (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U) :
    leafTest G U A k = true ↔
      ∃ g : GuideTree n, g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g := by
  rw [leafTest,decide_eq_true_eq,← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨q,s⟩,m⟩
    obtain ⟨_,_,_,_,_,g,_,_,rest⟩ := catalogue_sound sym m
    exact ⟨g,rest⟩
  rintro ⟨g,l,all,c,w⟩
  obtain ⟨q,s,m,_⟩ := root_of_candidate sym sub l all c w
  exact ⟨(q,s),m⟩

theorem leafTest_width (sym : ∀ x y, G x y = G y x) :
    leafTest G univ A k = true ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [leafTest_iff sym (subset_univ _)]
  constructor
  · rintro ⟨g,l,all,c,w⟩
    obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
      (fun _ _ e => e) l all c w
    exact ⟨T⟩
  exact Select.Fatness.from_treewidth (fun _ _ e => e)

end HasseJump.Frontier.Detour.Leaf
