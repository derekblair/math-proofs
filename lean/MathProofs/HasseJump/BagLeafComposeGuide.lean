import MathProofs.HasseJump.BagLeafComposeFork
import MathProofs.HasseJump.BagLeafCatalogue

/-! # A sound restricted scan over an arbitrary binary guide

Leaves use the full catalogue. At a fork retain only the roots
containing the second input intersection and the outgoing intersection.
No such condition is imposed on the first input. An arbitrary choice
of local directories and mask prices is safe for this one direction.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide

abbrev Offer (n : ℕ) := Target n × Area n

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U P Z : Area n}
  {d l r : GuideTree n} {s : Offer n}

abbrev Prices (n : ℕ) := Area n → Area n → Area n → ℕ

abbrev Pools (n : ℕ) := Config n → Target n → Target n → List (Cell n)

def site (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (P U : Area n)
    (l r : GuideTree n) : Config n :=
  ⟨G,U,U ∩ l.bag,U ∩ r.bag,P ∩ U,price (GuideTree.fork U l r).names (P ∩ U),k+1⟩

def relay (pool : Pools n) (c : Config n) (x y : Offer n) :=
  ((roots c (pool c x.1 y.1) x.1 y.1).filter fun v =>
    c.second ⊆ v.bag ∧ c.outgoing ⊆ v.bag).image fun v =>
      (v.out.target,(x.2 ∪ v.bag) ∪ y.2)

def guideRecords (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (pool : Pools n) :
    GuideTree n → Area n → Finset (Offer n)
  | .tip U, P =>
    (catalogue G U (P ∩ U) k).biUnion fun q =>
      (Leaf.roots G U (P ∩ U) k q.2).image (Prod.mk q.2)
  | .fork U l r, P =>
    let a := guideRecords G k price pool l U
    let b := guideRecords G k price pool r U
    a.biUnion fun x => b.biUnion fun y => relay pool (site G k price P U l r) x y

theorem side_cut (sym : ∀ i j, G i j = G j i) (inside : d.Inside G P)
    (wide : P ⊆ Z) : Split G d.names Z := by
  have stays (x : Fin n) (m : x ∈ d.names ∪ Z) (miss : x ∉ Z) (y : Fin n)
      (e : G x y = true) : x ∈ d.names ∧ y ∈ d.names := by
    have a := (mem_union.mp m).resolve_right miss
    obtain ⟨_,h,_,i⟩ := inside x (mem_sdiff.mpr ⟨a,fun j => miss (wide j)⟩) y e
    exact ⟨a,GuideTree.subset_names_of_bag h i⟩
  intro x m y h e
  by_cases a : x ∈ Z
  · by_cases b : y ∈ Z
    · exact .inr ⟨a,b⟩
    exact .inl (stays y h b x ((sym x y) ▸ e)).symm
  exact .inl (stays x m a y e)

theorem side_cut_flip (sym : ∀ i j, G i j = G j i) (inside : d.Inside G P)
    (wide : P ⊆ Z) : Split G Z d.names := by
  intro x m y h e
  rw [union_comm] at m h
  exact (side_cut sym inside wide x m y h e).symm

variable {price : Prices n} {pool : Pools n}

theorem guide_sound (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P)
    (hit : s ∈ guideRecords G k price pool d P) :
    ∃ g, Whole G d.names k g ∧ Realizes d.names (P ∩ d.bag) k s.1 g ∧ g.bag = s.2 := by
  induction d generalizing P s with
  | tip U =>
    rw [guideRecords] at hit
    obtain ⟨q,_,x⟩ := mem_biUnion.mp hit
    obtain ⟨B,a,rfl⟩ := mem_image.mp x
    obtain ⟨g,p,l,all,c,root⟩ := (Leaf.mem_roots sym).mp a
    obtain ⟨u,e,f⟩ := p
    exact ⟨g,⟨l,all,c,f.small⟩,⟨u,e,f⟩,root⟩
  | fork U l r il ir =>
    obtain ⟨ll,lr,ul,ur,both⟩ := link
    have el : l.Inside G U := inside.child (r := r) rfl rfl lift both
    have er : r.Inside G U := inside.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    rw [guideRecords] at hit
    obtain ⟨a,ma,j⟩ := mem_biUnion.mp hit
    obtain ⟨b,mb,res⟩ := mem_biUnion.mp j
    obtain ⟨v,m,rfl⟩ := mem_image.mp res
    obtain ⟨h,second,out⟩ := mem_filter.mp m
    obtain ⟨g,x,p,ga⟩ := il ll ul el ma
    obtain ⟨w,y,q,wb⟩ := ir lr ur er mb
    have share : l.names ∩ U ⊆ U ∩ l.bag := by
      rw [inter_comm]
      exact subset_inter inter_subset_left ul
    have common : (l.names ∪ U) ∩ r.names ⊆ U ∩ r.bag := by
      intro z m
      obtain ⟨u,i⟩ := mem_inter.mp m
      have j : z ∈ U := (mem_union.mp u).elim (fun b => both (mem_inter.mpr ⟨b,i⟩)) id
      exact mem_inter.mpr ⟨j,ur (mem_inter.mpr ⟨j,i⟩)⟩
    obtain ⟨z,ok,root,_,_,f⟩ := relay_fork (c := site G k price P U l r) sym rfl h
      share common second out (side_cut sym el subset_rfl)
      (side_cut_flip sym er subset_union_right) p q x y
    have names : (GuideTree.fork U l r).names = (l.names ∪ U) ∪ r.names := by
      rw [GuideTree.names]
      ac_rfl
    rw [names]
    exact ⟨z,ok,f,by rw [root,combined,ga,wb]⟩

theorem guide_width (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G)
    (hit : (guideRecords G k price pool d ∅).Nonempty) :
    TreewidthLE (fun x y => G x y = true) k := by
  obtain ⟨s,m⟩ := hit
  have inside : d.Inside G ∅ := fun x hx y e =>
    edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  obtain ⟨g,h,_⟩ := guide_sound sym link (by simp) inside m
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
    (fun _ _ e => e) h.linked (h.names.trans all) h.cover h.small
  exact ⟨T⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
