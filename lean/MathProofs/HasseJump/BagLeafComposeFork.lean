import MathProofs.HasseJump.BagLeafComposeCharge

/-! # A joint realization when the second intersection is at the root

The first input is unrestricted. Synchronize it with the local tree
and then join the second input at the combined root. When the outgoing
intersection is also there, retain a single tip and attach the assembly
below it. This includes the empty outgoing intersection at a guide root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {L R B : Area n}
  {c : Config n} {pool : List (Cell n)} {v : Cell n}
  {s t : Target n} {g h : GuideTree n}

structure Whole (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (g : GuideTree n) : Prop where
  linked : g.Linked
  names : g.names = U
  cover : g.Covers G
  small : Small k g

theorem Whole.join (x : Whole G L k g) (y : Whole G R k h)
    (cut : Split G L R) (left : L ∩ R ⊆ g.bag) (right : L ∩ R ⊆ h.bag)
    (fit : (g.bag ∪ h.bag).card ≤ k+1) :
    let z := GuideTree.fork (g.bag ∪ h.bag) g h
    Whole G (L ∪ R) k z ∧ Keeps g z ∧ Keeps h z := by
  let z := GuideTree.fork (g.bag ∪ h.bag) g h
  have a : Keeps g z := fun W m => ⟨W,mem_insert_of_mem (mem_union_left _ m),subset_rfl⟩
  have b : Keeps h z := fun W m => ⟨W,mem_insert_of_mem (mem_union_right _ m),subset_rfl⟩
  have names : z.names = g.names ∪ h.names :=
    union_eq_right.mpr (union_subset_union g.bag_subset_names h.bag_subset_names)
  have meet : g.names ∩ h.names ⊆ g.bag := by rw [x.names,y.names]; exact left
  have other : g.names ∩ h.names ⊆ h.bag := by rw [x.names,y.names]; exact right
  refine ⟨⟨⟨x.linked,y.linked,?_,?_,meet.trans subset_union_left⟩,
    by rw [names,x.names,y.names],join_cover cut x.names x.cover y.names y.cover names a b,
    small_fork.mpr ⟨fit,x.small,y.small⟩⟩,a,b⟩
  · rw [union_inter_distrib_right]
    exact union_subset inter_subset_left ((inter_subset_inter h.bag_subset_names subset_rfl).trans
      (by rw [inter_comm]; exact meet))
  rw [union_inter_distrib_right]
  exact union_subset ((inter_subset_inter g.bag_subset_names subset_rfl).trans other)
    inter_subset_left

theorem joined_fork (sym : ∀ i j, c.graph i j = c.graph j i) (cap : c.cap = k+1)
    (hit : v ∈ roots c pool s t) (share : L ∩ c.localBag ⊆ c.first)
    (common : (L ∪ c.localBag) ∩ R ⊆ c.second) (atRoot : c.second ⊆ v.bag)
    (cut : Split c.graph L c.localBag) (all : Split c.graph (L ∪ c.localBag) R)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    (x : Whole c.graph L k g) (y : Whole c.graph R k h) :
    ∃ z : GuideTree n, Whole c.graph ((L ∪ c.localBag) ∪ R) k z ∧
      z.bag = combined v g h ∧ Keeps g z ∧ Keeps h z := by
  obtain ⟨⟨_,_,_,_,_,_,ext⟩,_⟩ := compose_inputs sym cap hit
  obtain ⟨w,root,names,link,cover,small,keep,_⟩ :=
    ext L g share cut p x.linked x.names x.cover
  have left : (L ∪ c.localBag) ∩ R ⊆ w.bag := by
    rw [root]
    exact (common.trans atRoot).trans subset_union_right
  have right : (L ∪ c.localBag) ∩ R ⊆ h.bag := by
    obtain ⟨⟨_,_,b⟩,_,_,r⟩ := mem_roots.mp hit
    have eq := (mem_filter.mp (supplied_choice q)).2.1
    rw [(build_charges b).second t (by simp [r]),inter_eq_right.mpr atRoot] at eq
    exact common.trans (by rw [← eq]; exact inter_subset_left)
  have fit : (w.bag ∪ h.bag).card ≤ k+1 := by
    rw [root,← cap]
    exact (combined_fit hit p q).1
  have localSide : Whole c.graph (L ∪ c.localBag) k w := ⟨link,names,cover,small⟩
  obtain ⟨good,l,r⟩ := localSide.join y all left right fit
  exact ⟨_,good,by rw [GuideTree.bag,root,combined],keep.trans l,r⟩

/-- A root set containing the outgoing intersection permits all remaining
positions to be hidden under a single retained tip. -/
theorem relay_root {U : Area n} (hit : v ∈ roots c pool s t) (out : c.outgoing ⊆ v.bag)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    {z : GuideTree n} (ok : Whole c.graph U k z) (root : z.bag = combined v g h) :
    ∃ w : GuideTree n, Whole c.graph U k w ∧ w.bag = combined v g h ∧ Keeps z w ∧
      Realizes U c.outgoing k v.out.target w := by
  obtain ⟨⟨_,_,b⟩,_⟩ := mem_roots.mp hit
  have full : c.outgoing ⊆ z.bag := by
    rw [root]
    exact out.trans (subset_union_right.trans subset_union_left)
  have size := ok.small z.bag (by cases z <;> simp [GuideTree.bag,GuideTree.bags])
  have cost := (combined_fit hit p q).2
  rw [← root] at cost
  have choice : z.bag ∈ choices U c.outgoing k (v.bag ∩ c.outgoing) (amountOut c v) :=
    mem_filter.mpr ⟨mem_powerset.mpr (z.bag_subset_names.trans ok.names.le),
      (inter_eq_right.mpr full).trans (inter_eq_right.mpr out).symm,cost,size⟩
  let w := GuideTree.fork z.bag (.tip z.bag) z
  have names : w.names = z.names := by
    change z.bag ∪ (z.bag ∪ z.names) = z.names
    rw [union_eq_right.mpr z.bag_subset_names,union_eq_right.mpr z.bag_subset_names]
  have keep : Keeps z w := fun W m => ⟨W,mem_insert_of_mem (mem_union_right _ m),subset_rfl⟩
  refine ⟨w,⟨⟨trivial,ok.linked,inter_subset_left,inter_subset_left,inter_subset_left⟩,
    names.trans ok.names,?_,small_fork.mpr ⟨size,small_tip.mpr size,ok.small⟩⟩,root,keep,?_⟩
  · intro i u j v' e
    rw [names] at u v'
    obtain ⟨W,m,a,b⟩ := ok.cover i u j v' e
    exact ⟨W,mem_insert_of_mem (mem_union_right _ m),a,b⟩
  rw [(build_charges b).terminal out]
  exact ⟨_,.tip _ _,.hide (.tip choice) ok.small (inter_subset_right.trans full)⟩

theorem relay_fork (sym : ∀ i j, c.graph i j = c.graph j i) (cap : c.cap = k+1)
    (hit : v ∈ roots c pool s t) (share : L ∩ c.localBag ⊆ c.first)
    (common : (L ∪ c.localBag) ∩ R ⊆ c.second) (atRoot : c.second ⊆ v.bag)
    (out : c.outgoing ⊆ v.bag)
    (cut : Split c.graph L c.localBag) (all : Split c.graph (L ∪ c.localBag) R)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    (x : Whole c.graph L k g) (y : Whole c.graph R k h) :
    ∃ z : GuideTree n, Whole c.graph ((L ∪ c.localBag) ∪ R) k z ∧
      z.bag = combined v g h ∧ Keeps g z ∧ Keeps h z ∧
      Realizes ((L ∪ c.localBag) ∪ R) c.outgoing k v.out.target z := by
  obtain ⟨_,good,root,l,r⟩ := joined_fork sym cap hit share common atRoot cut all p q x y
  obtain ⟨z,m,e,keep,real⟩ := relay_root hit out p q good root
  exact ⟨z,m,e,l.trans keep,r.trans keep,real⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
