import MathProofs.HasseJump.BagGuideLayout
import MathProofs.HasseJump.BagGuideFirst

/-! # Testing the retained part of a fixed leaf expansion

A position prescribes its exact boundary mask and an upper bound on
private names. A row stores just the current bag and the union below it.
Graph edges include the required clique edges at hidden attachments.
The graph on the retained names and the expansion are inputs here.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide GuideTree

variable {n : ℕ} {G : Fin n → Fin n → Bool} {Z A M : Area n} {k : ℕ}
  {g l r : GuideTree n}

abbrev Row (n : ℕ) := Area n × Area n

def row (g : GuideTree n) : Row n := (g.bag,g.names)

/-- An edge incident to a private child name stays in that child. -/
def allows (G : Fin n → Fin n → Bool) (Z M : Area n) (v : Row n) : Bool :=
  decide (M ∩ v.2 ⊆ v.1 ∧ ∀ x ∈ v.2 \ M, ∀ y ∈ Z, G x y = true → y ∈ v.2)

def Valid (G : Fin n → Fin n → Bool) (Z : Area n) (g : GuideTree n) : Prop :=
  g.names ⊆ Z ∧ g.Linked ∧ g.Inside (induced G Z) g.bag

theorem Valid.covers (sym : ∀ x y, G x y = G y x) (v : Valid G Z g) : g.Covers G := by
  obtain ⟨sub,_,inside⟩ := v
  intro x hx y hy e
  by_cases a : x ∈ g.bag
  · by_cases b : y ∈ g.bag
    · exact ⟨g.bag,by cases g <;> simp [GuideTree.bag,GuideTree.bags],a,b⟩
    obtain ⟨C,hc,i,j⟩ := inside y (mem_sdiff.mpr ⟨hy,b⟩) x
      (induced_iff.mpr ⟨sub hy,sub hx,(sym x y) ▸ e⟩)
    exact ⟨C,hc,j,i⟩
  exact inside x (mem_sdiff.mpr ⟨hx,a⟩) y (induced_iff.mpr ⟨sub hx,sub hy,e⟩)

theorem child_valid (sub : g.names ⊆ Z) (link : g.Linked) (up : M ∩ g.names ⊆ g.bag)
    (inward : g.Inside (induced G Z) M) : Valid G Z g ∧ allows G Z M (row g) = true := by
  rw [allows, decide_eq_true_eq]
  refine ⟨⟨sub,link,?_⟩,up,?_⟩
  · intro x hx
    obtain ⟨m,off⟩ := mem_sdiff.mp hx
    exact inward x (mem_sdiff.mpr ⟨m,fun z => off (up (mem_inter.mpr ⟨z,m⟩))⟩)
  intro x hx y hy e
  obtain ⟨C,hc,_,i⟩ := inward x hx y
    (induced_iff.mpr ⟨sub (mem_sdiff.mp hx).1,hy,e⟩)
  exact subset_names_of_bag hc i

theorem valid_fork (sym : ∀ x y, G x y = G y x) :
    Valid G Z (fork M l r) ↔ M ⊆ Z ∧ Valid G Z l ∧ Valid G Z r ∧
      allows G Z M (row l) = true ∧ allows G Z M (row r) = true ∧ l.names ∩ r.names ⊆ M := by
  constructor
  · rintro ⟨sub,⟨ll,lr,upL,upR,both⟩,edges⟩
    obtain ⟨vl,al⟩ := child_valid
      (fun _ h => sub (mem_union_right _ (mem_union_left _ h))) ll upL
      (edges.child (r := r) rfl rfl inter_subset_left both)
    obtain ⟨vr,ar⟩ := child_valid
      (fun _ h => sub (mem_union_right _ (mem_union_right _ h))) lr upR
      (edges.child (r := l) (by rw [GuideTree.names,union_comm l.names]) (by rw [bags,union_comm l.bags])
        inter_subset_left (by rw [inter_comm]; exact both))
    exact ⟨fun _ h => sub (mem_union_left _ h),vl,vr,al,ar,both⟩
  rintro ⟨sub,vl,vr,al,ar,both⟩
  rw [allows, decide_eq_true_eq] at al ar
  refine ⟨union_subset sub (union_subset vl.1 vr.1),⟨vl.2.1,vr.2.1,al.1,ar.1,both⟩,?_⟩
  intro x hx y hy
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  obtain ⟨_,yz,e⟩ := induced_iff.mp hy
  rcases mem_union.mp ((mem_union.mp m).resolve_left off) with i | i
  · obtain ⟨C,hc,pair⟩ := vl.covers sym x i y (al.2 x (mem_sdiff.mpr ⟨i,off⟩) y yz e) e
    exact ⟨C,mem_insert_of_mem (mem_union_left _ hc),pair⟩
  obtain ⟨C,hc,pair⟩ := vr.covers sym x i y (ar.2 x (mem_sdiff.mpr ⟨i,off⟩) y yz e) e
  exact ⟨C,mem_insert_of_mem (mem_union_right _ hc),pair⟩

inductive Target (n : ℕ) where
  | tip (mask : Area n) (load : ℕ)
  | fork (mask : Area n) (load : ℕ) (left right : Target n)

def choices (Z A : Area n) (k : ℕ) (mask : Area n) (load : ℕ) :=
  Z.powerset.filter fun B => B ∩ A = mask ∧ (B \ A).card ≤ load ∧ B.card ≤ k+1

inductive Fits (Z A : Area n) (k : ℕ) : Target n → GuideTree n → Prop where
  | tip {B C i} : B ∈ choices Z A k C i → Fits Z A k (.tip C i) (.tip B)
  | fork {B C i s t a b} : B ∈ choices Z A k C i → Fits Z A k s a → Fits Z A k t b →
      Fits Z A k (.fork C i s t) (.fork B a b)

def combine (G : Fin n → Fin n → Bool) (Z B : Area n) (u v : Row n) : Finset (Row n) :=
  if allows G Z B u = true ∧ allows G Z B v = true ∧ u.2 ∩ v.2 ⊆ B then
    {(B,B ∪ (u.2 ∪ v.2))} else ∅

def table (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) : Target n → Finset (Row n)
  | .tip C i => (choices Z A k C i).image fun B => (B,B)
  | .fork C i s t =>
    let L := table G Z A k s
    let R := table G Z A k t
    (choices Z A k C i).biUnion fun B => L.biUnion fun u => R.biUnion (combine G Z B u)

theorem mem_table (sym : ∀ x y, G x y = G y x) (s : Target n) (v : Row n) :
    v ∈ table G Z A k s ↔ ∃ g, Fits Z A k s g ∧ Valid G Z g ∧ v = row g := by
  induction s generalizing v with
  | tip C i =>
    rw [table,mem_image]
    constructor
    · rintro ⟨B,m,rfl⟩
      refine ⟨_,.tip m,⟨mem_powerset.mp (mem_filter.mp m).1,trivial,?_⟩,rfl⟩
      intro x hx
      exact ((mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1).elim
    rintro ⟨g,fit,_,rfl⟩
    cases fit with
    | tip m => exact ⟨_,m,rfl⟩
  | fork C i s t il ir =>
    simp only [table,mem_biUnion]
    constructor
    · rintro ⟨B,m,u,h,v',j,lift⟩
      obtain ⟨l,fl,vl,rfl⟩ := (il u).mp h
      obtain ⟨r,fr,vr,rfl⟩ := (ir v').mp j
      unfold combine at lift
      split at lift
      · rename_i ok
        refine ⟨_,.fork m fl fr,(valid_fork sym).mpr
          ⟨mem_powerset.mp (mem_filter.mp m).1,vl,vr,ok⟩,mem_singleton.mp lift⟩
      simp at lift
    rintro ⟨g,fit,valid,rfl⟩
    cases fit with
    | @fork B _ _ _ _ a b m fl fr =>
      obtain ⟨_,vl,vr,ok⟩ := (valid_fork sym).mp valid
      refine ⟨B,m,row a,(il _).mpr ⟨a,fl,vl,rfl⟩,row b,(ir _).mpr ⟨b,fr,vr,rfl⟩,?_⟩
      change allows G Z B (row a) = true ∧ allows G Z B (row b) = true ∧
        (row a).2 ∩ (row b).2 ⊆ B at ok
      rw [combine,ite_eq_left ok]
      exact mem_singleton_self _

def accepts (G : Fin n → Fin n → Bool) (Z A : Area n) (k : ℕ) (s : Target n) :=
  decide (∃ v ∈ table G Z A k s, v.2 = Z)

theorem accepts_iff (sym : ∀ x y, G x y = G y x) (s : Target n) :
    accepts G Z A k s = true ↔ ∃ g, Fits Z A k s g ∧ g.Linked ∧ g.names = Z ∧ g.Covers G := by
  simp only [accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h,all⟩
    obtain ⟨g,fit,valid,rfl⟩ := (mem_table sym s v).mp h
    exact ⟨g,fit,valid.2.1,all,valid.covers sym⟩
  rintro ⟨g,fit,link,all,edges⟩
  refine ⟨row g,(mem_table sym s _).mpr ⟨g,fit,⟨all.le,link,?_⟩,rfl⟩,all⟩
  intro x hx y e
  obtain ⟨_,hy,hit⟩ := induced_iff.mp e
  exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit

theorem table_card (sym : ∀ x y, G x y = G y x) (s : Target n) :
    (table G Z A k s).card ≤ 3^Z.card := by
  rw [← card_colours]
  let f := fun v : Row n => (v.1, v.1 ∪ v.2)
  refine (card_le_card (show table G Z A k s ⊆ (colours Z).image f from ?_)).trans card_image_le
  intro v h
  obtain ⟨g,_,valid,rfl⟩ := (mem_table sym s v).mp h
  exact mem_image.mpr ⟨(g.bag,g.names \ g.bag),mem_colours.mpr
    ⟨g.bag_subset_names.trans valid.1,fun _ m => mem_sdiff.mpr
      ⟨valid.1 (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩⟩,
    Prod.ext rfl (union_sdiff_of_subset g.bag_subset_names)⟩

end HasseJump.Frontier.Detour.Leaf
