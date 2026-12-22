import MathProofs.HasseJump.Frontier

/-! # Two-sided terminal separators for recursive decomposition -/
namespace HasseJump.Frontier
open Finset
variable {V : Type} [DecidableEq V] (G : V → V → Prop)

/-- No edge in either orientation leaves A inside D. -/
def ClosedIn (D A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ D, G x y ∨ G y x → y ∈ A

omit [DecidableEq V] in
theorem component_exists (D : Finset V) (hd : D.Nonempty) :
    ∃ C ⊆ D, C.Nonempty ∧ ClosedIn G D C ∧ ConnectedSet G C := by
  classical
  let F := D.powerset.filter fun A => A.Nonempty ∧ ClosedIn G D A
  have d : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hd,
    fun _ _ _ hy _ => hy⟩
  obtain ⟨C,hc,m⟩ := exists_min_image F Finset.card ⟨D,d⟩
  obtain ⟨sub,hn,cl⟩ := mem_filter.mp hc
  refine ⟨C,mem_powerset.mp sub,hn,cl,?_⟩
  intro P hp step x hx
  have f : C.filter P ∈ F := by
    obtain ⟨a,ha,pa⟩ := hp
    refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans (mem_powerset.mp sub)),
      ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩,?_⟩
    intro u hu v hv e
    obtain ⟨cu,pu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨cl u cu v hv e,step u cu v (cl u cu v hv e) pu e⟩
  have eq := eq_of_subset_of_card_le (filter_subset P C) (m _ f)
  exact (mem_filter.mp (show x ∈ C.filter P from eq.symm ▸ hx)).2

theorem group_components (W S D : Finset V) (bal : Balanced G W S) (ds : Disjoint D S) :
    ∃ A ⊆ D, ClosedIn G D A ∧ 4 * (A ∩ W).card ≤ 3 * W.card ∧
      4 * ((D \ A) ∩ W).card ≤ 3 * W.card := by
  classical
  let F := D.powerset.filter fun A => ClosedIn G D A ∧ 4 * (A ∩ W).card ≤ 3 * W.card
  have z : ∅ ∈ F := by apply mem_filter.mpr; simp [ClosedIn]
  obtain ⟨A,ha,m⟩ := exists_max_image F Finset.card ⟨∅,z⟩
  obtain ⟨sub,cl,small⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp sub,cl,small,?_⟩
  by_contra! big
  have pos : 0 < ((D \ A) ∩ W).card := by omega
  obtain ⟨a,ha'⟩ := card_pos.mp pos
  obtain ⟨C,sc,hn,cc,conn⟩ := component_exists G (D \ A) ⟨a,(mem_inter.mp ha').1⟩
  have cd : C ⊆ D := sc.trans sdiff_subset
  have half := bal C conn (ds.mono_left cd)
  have dis : Disjoint (A ∩ W) ((D \ A) ∩ W) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_inter.mp k).1).2 (mem_inter.mp h).1
  have lim := card_le_card (show (A ∩ W) ∪ ((D \ A) ∩ W) ⊆ W from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at lim
  have f : A ∪ C ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp sub) cd),?_,?_⟩
    · intro u hu v hv e
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (cl u h v hv e)
      by_cases b : v ∈ A
      · exact mem_union_left _ b
      exact mem_union_right _ (cc u h v (mem_sdiff.mpr ⟨hv,b⟩) e)
    rw [union_inter_distrib_right]
    have := card_union_le (A ∩ W) (C ∩ W)
    omega
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (sc hx)).2 ((eq_of_subset_of_card_le subset_union_left
    (m _ f) : A = A ∪ C).symm ▸ (show x ∈ A ∪ C from mem_union_right _ hx))

end HasseJump.Frontier
