import MathProofs.HasseJump.BagLeafProjectPair
import MathProofs.HasseJump.BagLeafDualBounds
import MathProofs.HasseJump.BagLeafSynchronize
import MathProofs.HasseJump.BagLeafComplete

/-! # Exact root bags at a final join

The two subgraphs are induced and cover the edges. Enumerate only
complementary pairs on their intersection and ask each side about
its own targets. The resulting unions are exactly the possible root
bags for the full graph, even with an empty side or intersection.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide Select.Fatness

variable {n k : ℕ} {G : Fin n → Fin n → Bool}
  {U L R A B : Area n} {g h : GuideTree n} {s t : Target n}

def Split (G : Fin n → Fin n → Bool) (L R : Area n) :=
  ∀ x ∈ L ∪ R, ∀ y ∈ L ∪ R, G x y = true →
    (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)

theorem projected_root (sym : ∀ x y, G x y = G y x) (v : Valid G (L ∪ R) g)
    (all : g.names = L ∪ R) (sub : U ⊆ L ∪ R)
    (f : Fits U A k s (restrictTree U h)) (d : Grafts A k h g) :
    g.bag ∩ U ∈ roots G U A k s := by
  have names : (restrictTree U g).names = U := by
    rw [restrictTree,copy_names,union_empty,all,inter_eq_right.mpr sub]
  refine (mem_roots sym).mpr ⟨_,⟨_,.refl _,fixed_iff.mpr ⟨_,f,project_grafts d U⟩⟩,
    copy_linked U ∅ v.2.1,names,?_,by rw [copy_bag,inter_empty,union_empty]⟩
  intro x hx y hy edge
  rw [names] at hx hy
  obtain ⟨Q,m,i,j⟩ := v.covers sym x (all.symm ▸ sub hx) y (all.symm ▸ sub hy) edge
  obtain ⟨W,w,keep⟩ := copy_bags U ∅ m
  rw [union_empty] at keep
  exact ⟨W,w,keep (mem_inter.mpr ⟨i,hx⟩),keep (mem_inter.mpr ⟨j,hy⟩)⟩

theorem split_candidate (sym : ∀ x y, G x y = G y x) (l : g.Linked) (all : g.names = L ∪ R)
    (edges : g.Covers G) (size : Small k g) :
    ∃ s t, (s,t) ∈ probes (L ∩ R) k ∧ g.bag ∩ L ∈ roots G L (L ∩ R) k s ∧
      g.bag ∩ R ∈ roots G R (L ∩ R) k t := by
  have valid : Valid G (L ∪ R) g := by
    refine ⟨all.le,l,?_⟩
    intro x hx y e
    obtain ⟨_,hy,hit⟩ := induced_iff.mp e
    exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit
  obtain ⟨q,ne,clean,_,names,u,lab,m⟩ := normalize (A := L ∩ R) sym size valid
  have hit : q ∈ Shape.shapes (L ∩ R) := by
    change q.names = g.names ∩ (L ∩ R) at names
    rw [all,inter_eq_right.mpr (inter_subset_left.trans subset_union_left)] at names
    exact Shape.mem_shapes.mpr ⟨ne,names,clean⟩
  obtain ⟨z,f,v,eq⟩ := (mem_fixedRows sym).mp m
  obtain ⟨root,ns⟩ := Prod.mk.inj eq
  obtain ⟨b,p,d⟩ := fixed_iff.mp f
  obtain ⟨_,_,dual,a,c⟩ := projects rfl lab p
  obtain ⟨s,t,pair,ls,rt,_⟩ := dual.shorten
  rw [root]
  exact ⟨s,t,mem_probes.mpr ⟨q,hit,mem_pairs.mp pair⟩,
    ls.roots sym (projected_root sym v (ns.symm.trans all) subset_union_left a d),
    rt.roots sym (projected_root sym v (ns.symm.trans all) subset_union_right c d)⟩

theorem join_cover {z : GuideTree n} (cut : Split G L R)
    (lg : g.names = L) (cg : g.Covers G) (rh : h.names = R) (ch : h.Covers G)
    (names : z.names = g.names ∪ h.names) (a : Keeps g z) (b : Keeps h z) : z.Covers G := by
  intro x hx y hy edge
  rw [names,lg,rh] at hx hy
  rcases cut x hx y hy edge with ⟨i,j⟩ | ⟨i,j⟩
  · obtain ⟨Q,m,u,v⟩ := cg x (lg.symm ▸ i) y (lg.symm ▸ j) edge
    obtain ⟨W,w,sub⟩ := a Q m
    exact ⟨W,w,sub u,sub v⟩
  obtain ⟨Q,m,u,v⟩ := ch x (rh.symm ▸ i) y (rh.symm ▸ j) edge
  obtain ⟨W,w,sub⟩ := b Q m
  exact ⟨W,w,sub u,sub v⟩

def jointRoots (G : Fin n → Fin n → Bool) (L R : Area n) (k : ℕ) :=
  (probes (L ∩ R) k).biUnion fun p =>
    (roots G L (L ∩ R) k p.1).biUnion fun X => (roots G R (L ∩ R) k p.2).image (X ∪ ·)

theorem mem_jointRoots (sym : ∀ x y, G x y = G y x) (cut : Split G L R) :
    B ∈ jointRoots G L R k ↔
      ∃ g : GuideTree n, g.Linked ∧ g.names = L ∪ R ∧ g.Covers G ∧ Small k g ∧ g.bag = B := by
  constructor
  · intro hit
    obtain ⟨⟨s,t⟩,pair,m⟩ := mem_biUnion.mp hit
    obtain ⟨_,_,dual⟩ := mem_probes.mp pair
    obtain ⟨X,l,r⟩ := mem_biUnion.mp m
    obtain ⟨Y,q,rfl⟩ := mem_image.mp r
    obtain ⟨g,fg,lg,ng,cg,rfl⟩ := (mem_roots sym).mp l
    obtain ⟨h,fh,lh,nh,ch,rfl⟩ := (mem_roots sym).mp q
    obtain ⟨z,root,names,link,sm,a,b,_⟩ := dual.mate.synchronize fg fh lg lh
      (by rw [ng,nh])
    exact ⟨z,link,by rw [names,ng,nh],join_cover cut ng cg nh ch names a b,sm,root⟩
  rintro ⟨g,l,all,c,w,rfl⟩
  obtain ⟨s,t,p,a,b⟩ := split_candidate sym l all c w
  exact mem_biUnion.mpr ⟨(s,t),p,mem_biUnion.mpr ⟨_,a,mem_image.mpr
    ⟨_,b,by rw [← inter_union_distrib_left,← all,inter_eq_left.mpr g.bag_subset_names]⟩⟩⟩

theorem jointRoots_eq (sym : ∀ x y, G x y = G y x) (cut : Split G L R) {A : Area n}
    (sub : A ⊆ L ∪ R) : jointRoots G L R k = outputBags G (L ∪ R) A k := by
  ext W
  rw [mem_jointRoots sym cut,mem_outputBags sym sub]

theorem joint_width (sym : ∀ x y, G x y = G y x) (cut : Split G L R)
    (all : L ∪ R = univ) :
    (jointRoots G L R k).Nonempty ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [← leafTest_width (A := L ∩ R) sym,leafTest_iff sym (subset_univ _)]
  simp only [Finset.Nonempty,mem_jointRoots sym cut,all]
  constructor
  · rintro ⟨_,g,l,m,c,w,_⟩
    exact ⟨g,l,m,c,w⟩
  rintro ⟨g,l,m,c,w⟩
  exact ⟨_,g,l,m,c,w,rfl⟩

end HasseJump.Frontier.Detour.Leaf.Port
