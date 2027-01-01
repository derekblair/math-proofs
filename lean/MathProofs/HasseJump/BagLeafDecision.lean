import MathProofs.HasseJump.BagLeafExpand
import MathProofs.HasseJump.BagSelectToForest

/-! # The full decision for a prescribed leaf target

The witness separates a tree of retained bags from the whole decomposition.
Grafts can occur at any retained bag, including a tip. A hidden boundary
occurrence needs a retained occurrence in the very bag of attachment.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {s u : Target n} {g b : GuideTree n}

inductive Grafts (A : Area n) (k : ℕ) : GuideTree n → GuideTree n → Prop where
  | tip (B : Area n) : Grafts A k (.tip B) (.tip B)
  | fork {B l r x y} : Grafts A k l x → Grafts A k r y →
      Grafts A k (.fork B l r) (.fork B x y)
  | hide {b g h} : Grafts A k b g → Small k h → h.names ∩ A ⊆ g.bag →
      Grafts A k b (.fork g.bag g h)

theorem Grafts.root (d : Grafts A k b g) : g.bag = b.bag := by
  induction d with
  | tip | fork => rfl
  | hide _ _ _ ih => exact ih

theorem Grafts.boundary (d : Grafts A k b g) : g.names ∩ A = b.names ∩ A := by
  induction d with
  | tip => rfl
  | fork _ _ il ir => rw [GuideTree.names,GuideTree.names,union_inter_distrib_right,
      union_inter_distrib_right,union_inter_distrib_right,union_inter_distrib_right,il,ir]
  | @hide b g h _ _ ok ih =>
    rw [← ih,GuideTree.names,union_eq_right.mpr
      (g.bag_subset_names.trans subset_union_left),union_inter_distrib_right]
    exact union_eq_left.mpr (fun _ hx => mem_inter.mpr
      ⟨g.bag_subset_names (ok hx),(mem_inter.mp hx).2⟩)

theorem fixed_iff :
    Fixed U A k u g ↔ ∃ b, Fits U A k u b ∧ Grafts A k b g := by
  constructor
  · intro f
    induction f with
    | tip m => exact ⟨_,.tip m,.tip _⟩
    | fork m _ _ il ir =>
      obtain ⟨_,fl,dl⟩ := il
      obtain ⟨_,fr,dr⟩ := ir
      exact ⟨_,.fork m fl fr,.fork dl dr⟩
    | hide _ sh ok ih =>
      obtain ⟨b,f,d⟩ := ih
      exact ⟨b,f,.hide d sh ok⟩
  rintro ⟨b,f,d⟩
  induction d generalizing u with
  | tip => cases f with | tip m => exact .tip m
  | fork _ _ il ir => cases f with | fork m l r => exact .fork m (il l) (ir r)
  | hide _ sh ok ih => exact .hide (ih f) sh ok

def targetRows (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  fullRows G U A k (hidden G U k) s

def roots (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  ((targetRows G U A k s).filter fun v => v.2 = U).image Prod.fst

def passes (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  decide (roots G U A k s ≠ ∅)

theorem targetRows_card (sym : ∀ x y, G x y = G y x) :
    (targetRows G U A k s).card ≤ 3^U.card :=
  (full_sound sym s).card

theorem mem_roots (sym : ∀ x y, G x y = G y x) :
    B ∈ roots G U A k s ↔ ∃ g, Realizes U A k s g ∧
      g.Linked ∧ g.names = U ∧ g.Covers G ∧ g.bag = B := by
  simp only [roots,targetRows,mem_image,mem_filter]
  constructor
  · rintro ⟨v,⟨m,all⟩,eq⟩
    obtain ⟨g,f,h,rfl⟩ := (mem_fullRows sym).mp m
    exact ⟨g,f,h.2.1,all,h.covers sym,eq⟩
  rintro ⟨g,f,link,all,edges,rfl⟩
  refine ⟨row g,⟨(mem_fullRows sym).mpr ⟨g,f,⟨all.le,link,?_⟩,rfl⟩,all⟩,rfl⟩
  intro x hx y e
  obtain ⟨_,hy,hit⟩ := induced_iff.mp e
  exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit

theorem passes_iff (sym : ∀ x y, G x y = G y x) :
    passes G U A k s = true ↔
      ∃ u, Expansion s u ∧ ∃ b, Fits U A k u b ∧ ∃ g, Grafts A k b g ∧
        g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g := by
  rw [passes,decide_eq_true_eq,← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨B,m⟩
    obtain ⟨g,⟨u,e,f⟩,link,all,edges,_⟩ := (mem_roots sym).mp m
    obtain ⟨b,h,d⟩ := fixed_iff.mp f
    exact ⟨u,e,b,h,g,d,link,all,edges,f.small⟩
  rintro ⟨u,e,b,h,g,d,link,all,edges,_⟩
  exact ⟨g.bag,(mem_roots sym).mpr ⟨g,⟨u,e,fixed_iff.mpr ⟨b,h,d⟩⟩,link,all,edges,rfl⟩⟩

theorem passes_decomposition (sym : ∀ x y, G x y = G y x)
    (h : passes G univ A k s = true) :
    ∃ g, Realizes univ A k s g ∧
      ∃ T : Decomposition (fun x y => G x y = true) k, ∀ i, T.bag i ∈ g.bags := by
  obtain ⟨u,e,b,f,g,d,link,all,edges,small⟩ := (passes_iff sym).mp h
  exact ⟨g,⟨u,e,fixed_iff.mpr ⟨b,f,d⟩⟩,
    GuideTree.decomposition (fun _ _ h => h) link all edges small⟩

end HasseJump.Frontier.Detour.Leaf
