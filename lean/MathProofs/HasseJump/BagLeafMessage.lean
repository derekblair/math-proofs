import MathProofs.HasseJump.BagLeafSpread
import MathProofs.HasseJump.BagSelectLists

/-! # One message per attainable bag

The prescribed masks determine the boundary union at every target,
including an expanded target with attached branches. A message keeps
the smallest achievable union for its bag. The remaining names of any
larger row can be recovered by one unrestricted branch at that bag.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B D E F : Area n}
  {s t : Target n} {g : GuideTree n}

def Target.mask : Target n → Area n
  | .tip C _ | .fork C _ _ _ => C

def Target.boundary : Target n → Area n
  | .tip C _ => C
  | .fork C _ a b => C ∪ (a.boundary ∪ b.boundary)

theorem Fits.regions (h : Fits U A k s g) :
    g.bag ∩ A = s.mask ∧ g.names ∩ A = s.boundary := by
  induction h with
  | tip m => exact ⟨(mem_filter.mp m).2.1,(mem_filter.mp m).2.1⟩
  | fork m _ _ il ir =>
    refine ⟨(mem_filter.mp m).2.1,?_⟩
    rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right,
      (mem_filter.mp m).2.1,il.2,ir.2]
    rfl

theorem Expansion.regions (e : Expansion s t) :
    t.mask = s.mask ∧ t.boundary = s.boundary := by
  induction e with
  | tip => exact ⟨rfl,rfl⟩
  | fork _ _ il ir =>
    refine ⟨rfl,?_⟩
    rw [Target.boundary,Target.boundary,il.2,ir.2]
  | @more C i a b u _ ih =>
    refine ⟨rfl,?_⟩
    change C ∪ (u.boundary ∪ ∅) = (Target.fork C i a b).boundary
    rw [ih.2,union_empty,union_eq_right.mpr
      (show C ⊆ (Target.fork C i a b).boundary from subset_union_left)]

theorem target_scope (sym : ∀ x y, G x y = G y x)
    (m : (B,F) ∈ targetRows G U A k s) :
    B ⊆ F ∧ F ⊆ U ∧ B.card ≤ k+1 ∧ B ∩ A = s.mask ∧
      F ∩ A = s.boundary ∧ ClosedAt G U B F := by
  obtain ⟨g,⟨_,e,f⟩,v,eq⟩ := (mem_fullRows sym).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have cap := f.small g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags])
  obtain ⟨b,q,d⟩ := fixed_iff.mp f
  refine ⟨g.bag_subset_names,v.1,cap,?_,?_,v.closedAt⟩
  · rw [d.root,q.regions.1,e.regions.1]
  rw [d.boundary,q.regions.2,e.regions.2]

def messages (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) : Rows n :=
  (targetRows G U A k s).image fun v => (v.1,forced G U v.1 s.boundary)

def restores (A : Area n) (H : Rows n) (B D F : Area n) : Bool :=
  decide (D ⊆ F ∧ F ∩ A ⊆ D ∧ (B,B ∪ (F \ D)) ∈ H)

theorem target_reduce (sym : ∀ x y, G x y = G y x)
    (m : (B,F) ∈ targetRows G U A k s) :
    let L := forced G U B s.boundary
    (B,L) ∈ targetRows G U A k s ∧ restores A (hidden G U k) B L F = true := by
  obtain ⟨root,_,_,_,names,closed⟩ := target_scope sym m
  have seed : s.boundary ⊆ F := by rw [← names]; exact inter_subset_left
  have sub : forced G U B s.boundary ⊆ F := union_subset root (closed.spread_subset seed)
  have keep : F ∩ A ⊆ forced G U B s.boundary := by rw [names]; exact seeds_forced
  exact ⟨clip_target sym m subset_union_left sub keep (forced_closed sym),
    decide_eq_true ⟨sub,keep,clip_hidden sym m subset_union_left
      (union_subset root sdiff_subset) (closed.remainder sym (forced_closed sym))⟩⟩

theorem mem_messages (sym : ∀ x y, G x y = G y x) :
    (B,D) ∈ messages G U A k s ↔
      (B,D) ∈ targetRows G U A k s ∧ D = forced G U B s.boundary := by
  constructor
  · intro hit
    obtain ⟨⟨C,F⟩,m,eq⟩ := mem_image.mp hit
    change (C,forced G U C s.boundary) = (B,D) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(target_reduce sym m).1,rfl⟩
  rintro ⟨m,rfl⟩
  exact mem_image.mpr ⟨_,m,rfl⟩

theorem messages_unique (sym : ∀ x y, G x y = G y x)
    (a : (B,D) ∈ messages G U A k s) (b : (B,E) ∈ messages G U A k s) : D = E :=
  ((mem_messages sym).mp a).2.trans ((mem_messages sym).mp b).2.symm

theorem messages_card (sym : ∀ x y, G x y = G y x) :
    (messages G U A k s).card ≤ ((U \ A).card+1)^(k+1) := by
  let f := fun X : Area n => (X ∪ s.mask,forced G U (X ∪ s.mask) s.boundary)
  refine (card_le_card (show messages G U A k s ⊆
    (Select.localSets (U \ A) (k+1)).image f from ?_)).trans
    (card_image_le.trans (Select.local_card _ _))
  rintro ⟨W,J⟩ hit
  obtain ⟨m,rfl⟩ := (mem_messages sym).mp hit
  obtain ⟨root,sub,cap,mask,_⟩ := target_scope sym m
  have eq : (W \ A) ∪ s.mask = W := by
    rw [← mask]
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  exact mem_image.mpr ⟨W \ A,Select.local_mem (sdiff_subset_sdiff (root.trans sub) subset_rfl)
    ((card_le_card sdiff_subset).trans cap),by simp only [f,eq]⟩

theorem restore_target (sym : ∀ x y, G x y = G y x)
    (m : (B,D) ∈ targetRows G U A k s) (h : restores A (hidden G U k) B D F = true) :
    (B,F) ∈ targetRows G U A k s := by
  rw [restores,decide_eq_true_eq] at h
  obtain ⟨sub,keep,branch⟩ := h
  obtain ⟨g,a,v,eq⟩ := (mem_fullRows sym).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨u,sm,w,eu⟩ := (mem_hidden sym).mp branch
  have rb : g.bag = u.bag := (Prod.mk.inj eu).1
  have names : u.names = g.bag ∪ (F \ g.names) := (Prod.mk.inj eu).2.symm
  have mask : u.names ∩ A ⊆ g.bag := by
    rw [names]
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    rcases mem_union.mp i with b | extra
    · exact b
    obtain ⟨f,off⟩ := mem_sdiff.mp extra
    exact (off (keep (mem_inter.mpr ⟨f,j⟩))).elim
  have meet : g.names ∩ u.names ⊆ g.bag := by
    rw [names]
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    exact (mem_union.mp j).resolve_right (fun h => (mem_sdiff.mp h).2 i)
  have left := (child_valid v.1 v.2.1 inter_subset_left v.2.2).2
  have right : allows G U g.bag (row u) = true := by
    rw [rb]
    exact (child_valid w.1 w.2.1 inter_subset_left w.2.2).2
  refine (mem_fullRows sym).mpr ⟨.fork g.bag g u,a.hide sm mask,
    (valid_fork sym).mpr ⟨g.bag_subset_names.trans v.1,v,w,left,right,meet⟩,Prod.ext rfl ?_⟩
  change F = g.bag ∪ (g.names ∪ u.names)
  rw [names]
  ext x
  have lift : x ∈ g.bag → x ∈ g.names := fun h => g.bag_subset_names h
  have into : x ∈ g.names → x ∈ F := fun h => sub h
  simp only [mem_union,mem_sdiff]
  tauto

/-- This recovers all partial rows, including rows that omit leaf names. -/
theorem target_messages (sym : ∀ x y, G x y = G y x) :
    (B,F) ∈ targetRows G U A k s ↔
      ∃ D, (B,D) ∈ messages G U A k s ∧ restores A (hidden G U k) B D F = true := by
  constructor
  · intro m
    exact ⟨_,mem_image.mpr ⟨_,m,rfl⟩,(target_reduce sym m).2⟩
  rintro ⟨D,m,h⟩
  exact restore_target sym ((mem_messages sym).mp m).1 h

/-- At a given parent only one union needs testing for each child bag.
The upper bound R can exclude the private names of a sibling. -/
theorem child_messages (sym : ∀ x y, G x y = G y x) {P R : Area n} :
    (∃ W, (B,W) ∈ targetRows G U A k s ∧ allows G U P (B,W) = true ∧ W ⊆ R) ↔
      ∃ L, (B,L) ∈ messages G U A k s ∧
        restores A (hidden G U k) B L (toward G U P L) = true ∧
        allows G U P (B,toward G U P L) = true ∧ toward G U P L ⊆ R := by
  constructor
  · rintro ⟨W,m,pass,sub⟩
    obtain ⟨L,msg,test⟩ := (target_messages sym).mp m
    have root := (target_scope sym ((mem_messages sym).mp msg).1).1
    rw [restores,decide_eq_true_eq] at test
    obtain ⟨row',ok,inside⟩ := clip_child sym m pass root test.1 test.2.1
    obtain ⟨J,msg',test'⟩ := (target_messages sym).mp row'
    rw [messages_unique sym msg' msg] at test'
    exact ⟨L,msg,test',ok,inside.trans sub⟩
  rintro ⟨L,msg,test,ok,inside⟩
  exact ⟨_,(target_messages sym).mpr ⟨L,msg,test⟩,ok,inside⟩

def messageRoots (U A : Area n) (H L : Rows n) :=
  (L.filter fun v => restores A H v.1 v.2 U = true).image Prod.fst

theorem roots_messages (sym : ∀ x y, G x y = G y x) :
    roots G U A k s = messageRoots U A (hidden G U k) (messages G U A k s) := by
  ext W
  simp only [roots,messageRoots,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨C,F⟩,⟨m,h⟩,eq⟩
    change F = U at h
    subst F
    obtain ⟨D,a,b⟩ := (target_messages sym).mp m
    exact ⟨(C,D),⟨a,b⟩,eq⟩
  rintro ⟨⟨C,D⟩,⟨m,h⟩,eq⟩
  exact ⟨(C,U),⟨(target_messages sym).mpr ⟨D,m,h⟩,rfl⟩,eq⟩

end HasseJump.Frontier.Detour.Leaf
