import MathProofs.HasseJump.BagLeafDual

/-! # Splitting a fixed tree at an arbitrary intersection

Read actual private sizes on the first restriction and give the
remaining capacity to the second. Both projections use the same
positions, even inside a long group. Grafts project independently.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide Profile Select.Fatness

variable {n k i : ℕ} {L R A B C U : Area n}
  {g h : GuideTree n} {q : Shape n} {s t : Target n}

abbrev restrictTree (L : Area n) (g : GuideTree n) := Select.Fatness.copy L ∅ g

theorem project_grafts (d : Grafts A k g h) (U : Area n) :
    Grafts A k (restrictTree U g) (restrictTree U h) := by
  unfold restrictTree
  induction d with
  | tip => exact .tip _
  | fork _ _ il ir =>
    simp only [Select.Fatness.copy,inter_empty,union_empty]
    exact .fork il ir
  | @hide _ a b _ sm off ih =>
    have root : (Select.Fatness.copy U ∅ a).bag = a.bag ∩ U := by
      rw [copy_bag,inter_empty,union_empty]
    rw [Select.Fatness.copy,inter_empty,union_empty,← root]
    refine .hide ih (sm.project U) ?_
    rw [copy_names,union_empty,copy_bag,inter_empty,union_empty]
    intro x hx
    obtain ⟨m,i⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨off (mem_inter.mpr ⟨(mem_inter.mp m).1,i⟩),(mem_inter.mp m).2⟩

theorem split_choice (eq : A = L ∩ R) (m : B ∈ choices (L ∪ R) A k C i) :
    let x := ((B ∩ L) \ A).card
    C.card + x ≤ k+1 ∧ B ∩ L ∈ choices L A k C x ∧
      B ∩ R ∈ choices R A k C (k+1-C.card-x) := by
  obtain ⟨_,mask,_,small⟩ := mem_filter.mp m
  have keep (D : Area n) (hd : A ⊆ D) : B ∩ D ∩ A = C := by
    rw [inter_assoc,inter_eq_right.mpr hd,mask]
  have apart : Disjoint ((B ∩ L) \ A) ((B ∩ R) \ A) := by
    refine disjoint_left.mpr fun u hu hv => (mem_sdiff.mp hu).2 ?_
    rw [eq]
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hu).1).2,(mem_inter.mp (mem_sdiff.mp hv).1).2⟩
  have sum := card_le_card (union_subset
    (sdiff_subset_sdiff (show B ∩ L ⊆ B from inter_subset_left) (subset_refl A))
    (sdiff_subset_sdiff (show B ∩ R ⊆ B from inter_subset_left) (subset_refl A)))
  rw [card_union_of_disjoint apart] at sum
  have c := card_sdiff_add_card_inter B A
  rw [mask] at c
  exact ⟨by omega,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
    keep L (by rw [eq]; exact inter_subset_left),le_rfl,(card_le_card inter_subset_left).trans small⟩,
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      keep R (by rw [eq]; exact inter_subset_right),by omega,(card_le_card inter_subset_left).trans small⟩⟩

def Projects (L R A : Area n) (k : ℕ) (q : Shape n) (s : Target n) :=
  ∀ {g}, Fits (L ∪ R) A k s g → ∃ a b, Dual k false q a b ∧
    Fits L A k a (restrictTree L g) ∧ Fits R A k b (restrictTree R g)

theorem project_pad {D : Area n} (f : Fits (L ∪ R) A k (.tip ∅ 0) g) :
    Fits D A k (.tip ∅ 0) (restrictTree D g) := by
  cases f with
  | @tip B _ _ m =>
    obtain ⟨_,e,w,_⟩ := mem_filter.mp m
    have c := card_sdiff_add_card_inter B A
    rw [e,card_empty] at c
    have empty : B = ∅ := card_eq_zero.mp (by omega)
    subst B
    unfold restrictTree
    rw [Select.Fatness.copy,empty_inter,inter_empty,union_empty]
    exact .tip (by simp [choices])

theorem project_segment {l r : Shape n} {w : List ℕ} (eq : A = L ∩ R)
    (a : Projects L R A k l s) (b : Projects L R A k r t) (ne : w ≠ [])
    (f : Fits (L ∪ R) A k (segment C s t w) g) :
    ∃ u x y z v, u ≠ [] ∧ (∀ j ∈ u, j ≤ k+1-C.card) ∧ C.card ≤ k+1 ∧
      Dual k false l x z ∧ Dual k false r y v ∧
      Fits L A k (segment C x y u) (restrictTree L g) ∧
      Fits R A k (segment C z v (spare (k+1-C.card) u)) (restrictTree R g) := by
  induction w generalizing g with
  | nil => exact (ne rfl).elim
  | cons i w ih =>
    cases w with
    | nil =>
      rw [segment] at f
      cases f with
      | @fork B _ _ _ _ _ _ m fl fr =>
        obtain ⟨cap,ml,mr⟩ := split_choice eq m
        obtain ⟨x,z,dx,lx,rz⟩ := a fl
        obtain ⟨y,v,dy,ly,rv⟩ := b fr
        refine ⟨[((B ∩ L) \ A).card],x,y,z,v,by simp,by simp; omega,by omega,dx,dy,?_,?_⟩
        · rw [restrictTree,Select.Fatness.copy,inter_empty,union_empty]
          exact .fork ml lx ly
        rw [restrictTree,Select.Fatness.copy,inter_empty,union_empty]
        exact .fork mr rz rv
    | cons j js =>
      rw [segment] at f
      cases f with
      | @fork B _ _ _ _ _ _ m fl fr =>
        obtain ⟨cap,ml,mr⟩ := split_choice eq m
        obtain ⟨u,x,y,z,v,ne',ok,sm,dx,dy,hl,hr⟩ := ih (by simp) fl
        refine ⟨((B ∩ L) \ A).card :: u,x,y,z,v,by simp,
          List.forall_mem_cons.mpr ⟨by omega,ok⟩,sm,dx,dy,?_,?_⟩
        · rw [restrictTree,Select.Fatness.copy,inter_empty,union_empty]
          cases u with
          | nil => exact (ne' rfl).elim
          | cons => exact .fork ml hl (project_pad fr)
        rw [restrictTree,Select.Fatness.copy,inter_empty,union_empty]
        cases u with
        | nil => exact (ne' rfl).elim
        | cons => exact .fork mr hr (project_pad fr)

theorem projects (eq : A = L ∩ R) (lab : Labels k false q s) : Projects L R A k q s := by
  induction lab with
  | pad =>
    intro g f
    exact ⟨_,_,.pad,project_pad f,project_pad f⟩
  | tip =>
    intro g f
    cases f with
    | tip m =>
      obtain ⟨cap,ml,mr⟩ := split_choice eq m
      simp only [restrictTree,Select.Fatness.copy,inter_empty,union_empty]
      exact ⟨_,_,.tip cap,.tip ml,.tip mr⟩
  | fork _ ne _ _ _ _ il ir =>
    intro g f
    obtain ⟨u,_,_,_,_,nz,cap,small,dx,dy,l,r⟩ := project_segment eq il ir ne f
    exact ⟨_,_,.fork small nz (by simp) cap dx dy,l,r⟩

end HasseJump.Frontier.Detour.Leaf.Port
