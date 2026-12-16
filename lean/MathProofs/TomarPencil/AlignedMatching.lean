import MathProofs.TomarPencil.AlignedHits

/-! A local vertex transports rows bijectively between any two aligned
subarrays missed by its anchor. This gives a Hall test on the candidate
pool before enumerating the vertices. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {Y Z : Finset P} {o : P} {l m t : L} {F : Finset (Finset L)}

theorem anchor_target (A : T.Subarray S.extra Y) (a : o ∈ S.axisPts) (g : t ∈ S.anchors o)
    (zero : S.weight Y t = 0) (r : l ∈ A.rows) : (l,t) ∈ S.targets := by
  obtain ⟨V,v,j⟩ := mem_biUnion.mp g
  obtain ⟨k,n,_,_⟩ := S.in_bundle v a j
  have line := S.row_line (A.sub r)
  have sub : S.block l ⊆ S.painted Y := inter_eq_left.mp
    (eq_of_subset_of_card_le inter_subset_left
      (by rw [(S.four _ line).1]; exact (S.full_row A r).symm.le))
  have d : Disjoint (S.block t) (S.painted Y) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨line,k⟩,d.symm.mono_left sub⟩,?_⟩
  intro h
  obtain ⟨_,_,p⟩ := mem_biUnion.mp h
  exact n (mem_filter.mp ((mem_insert.mp (pair_iff.mp p).2.1).resolve_left
    (mem_filter.mp j).2.1)).1

theorem Vertex.row (f : S.Vertex t F) (A : T.Subarray S.extra Y)
    (a : o ∈ S.axisPts) (g : t ∈ S.anchors o) (zero : S.weight Y t = 0) (r : l ∈ A.rows) :
    ∃! R, R ∈ F ∧ l ∈ R := by
  obtain ⟨R,i,u⟩ := f.2.2.2.2 _ (anchor_target A a g zero r)
  have n : l ≠ t := by
    obtain ⟨V,v,j⟩ := mem_biUnion.mp g
    exact fun e => (S.in_bundle v a j).2.1 (e ▸ A.sub r)
  refine ⟨R,⟨i,complete_row u (A.sub r)⟩,?_⟩
  rintro B ⟨b,k⟩
  exact f.2.2.1 _ b _ i (l,t)
    (pair_iff.mpr ⟨mem_union_left _ k,f.2.2.2.1 _ b,n⟩)
    (pair_iff.mpr ⟨u,f.2.2.2.1 _ i,n⟩)

def available (S : T.Skeleton) (t : L) (l m : L) : Prop :=
  ∃ R ∈ S.candidates, t ∈ S.complete R ∧ l ∈ R ∧ m ∈ R

theorem Vertex.transport (f : S.Vertex t F) (A : T.Subarray S.extra Y) (B : T.Subarray S.extra Z)
    (p : ∀ V ∈ S.cols, S.Straight Y V o) (q : ∀ V ∈ S.cols, S.Straight Z V o)
    (a : o ∈ S.axisPts) (g : t ∈ S.anchors o) (z : S.weight Y t = 0) (w : S.weight Z t = 0) :
    ∃ h : L → L, Set.InjOn h A.rows ∧ A.rows.image h = B.rows ∧
      ∀ l ∈ A.rows, ∃ R ∈ F, l ∈ R ∧ h l ∈ R := by
  classical
  have pick (l) (r : l ∈ A.rows) : ∃ m ∈ B.rows, ∃ R ∈ F, l ∈ R ∧ m ∈ R := by
    obtain ⟨R,⟨i,k⟩,_⟩ := f.row A a g z r
    obtain ⟨m,⟨j,b⟩,_⟩ := hits_once B q (f.1 i) a g (f.2.2.2.1 _ i) w
    exact ⟨m,b,R,i,k,j⟩
  let h (l) := if r : l ∈ A.rows then (pick _ r).choose else l
  have spec (l) (r : l ∈ A.rows) : h l ∈ B.rows ∧ ∃ R ∈ F, l ∈ R ∧ h l ∈ R := by
    simpa only [h,dite_eq_left r] using (pick _ r).choose_spec
  have inj : Set.InjOn h A.rows := by
    intro l i m j e
    obtain ⟨b,R,u,v,x⟩ := spec _ i
    obtain ⟨_,C,c,d,y⟩ := spec _ j
    rw [← e] at y
    have eq := (f.row B a g w b).unique ⟨u,x⟩ ⟨c,y⟩
    subst C
    exact (hits_once A p (f.1 u) a g (f.2.2.2.1 _ u) z).unique ⟨v,i⟩ ⟨d,j⟩
  refine ⟨h,inj,eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ i => (spec _ i).1)) ?_,
    fun _ i => (spec _ i).2⟩
  rw [card_image_iff.mpr inj,A.nine,B.nine]

noncomputable def reach (S : T.Skeleton) (t : L) (J B : Finset L) := by
  classical
  exact B.filter fun m => ∃ l ∈ J, S.available t l m

def Hall (S : T.Skeleton) (o : P) : Prop :=
  ∀ t ∈ S.anchors o, ∀ Y Z, ∀ A : T.Subarray S.extra Y, ∀ B : T.Subarray S.extra Z,
    (∀ V ∈ S.cols, S.Straight Y V o) → (∀ V ∈ S.cols, S.Straight Z V o) →
    S.weight Y t = 0 → S.weight Z t = 0 →
    ∀ J ⊆ A.rows, J.card ≤ (S.reach t J B.rows).card

theorem Clique.hall (f : S.Clique o t F) (a : o ∈ S.axisPts) : S.Hall o := by
  classical
  obtain ⟨G,_,v,_⟩ := f
  intro s i Y Z A B p q z w J j
  obtain ⟨h,inj,b,k⟩ := (v _ i).transport A B p q a i z w
  have sub : J.image h ⊆ S.reach s J B.rows := by
    intro y l
    obtain ⟨x,r,rfl⟩ := mem_image.mp l
    obtain ⟨R,g,m,n⟩ := k x (j r)
    have hb : h x ∈ B.rows := b ▸ mem_image_of_mem h (j r)
    exact mem_filter.mpr ⟨hb,x,r,R,(v _ i).1 g,(v _ i).2.2.2.1 _ g,m,n⟩
  have small : Set.InjOn h J := fun _ u _ r => inj (j u) (j r)
  exact (card_image_iff.mpr small).symm.le.trans (card_le_card sub)

end TomarPencil.TD.Skeleton
