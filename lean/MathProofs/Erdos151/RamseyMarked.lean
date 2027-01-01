import MathProofs.Erdos151.RamseyMiddle

/-! Each opposite pair of the middle square marks a single vertex
in each cluster, in matched pairs on opposite sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x y z i j v w : V}

def Marked (G : SimpleGraph V) (S : Finset V) (i : V) :=
  ∃ x ∈ middle G S, G.Adj x i

def Hit (G : SimpleGraph V) (x y i : V) := G.Adj x i ∨ G.Adj y i

theorem Hit.marked (g : Gap G S x y) (e : Hit G x y i) : Marked G S i :=
  e.elim (fun t => ⟨x,g.left,t⟩) (fun t => ⟨y,g.right,t⟩)

variable [Fintype V]

theorem Floor20.inner (h : Floor20 G S) : Uniform G (middle G S) 2 := by
  intro x a
  have low := h.middle_min a
  by_contra ne
  have size := h.middle_count.2
  have sub : neighborsIn G (middle G S) x ⊆ middle G S := filter_subset _ _
  have only : middle G S \ neighborsIn G (middle G S) x = {x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a,fun e => (mem_neighbors.mp e).2.ne rfl⟩)
    rw [card_sdiff_of_subset sub,card_singleton]
    omega
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (neighborsIn G (middle G S) x).card by omega)
  obtain ⟨my,e⟩ := mem_neighbors.mp m
  have bound : neighborsIn G (middle G S) y ⊆ {x} := by
    rw [← only]
    intro z u
    obtain ⟨mz,f⟩ := mem_neighbors.mp u
    exact mem_sdiff.mpr ⟨mz,fun t => h.thin.tf (h.middle_info a).1 (h.middle_info my).1
      (h.middle_info mz).1 e (mem_neighbors.mp t).2 f⟩
  have := card_le_card bound
  rw [card_singleton] at this
  have := h.middle_min my
  omega

theorem Floor20.gap (h : Floor20 G S) (m : x ∈ middle G S) : ∃ y, Gap G S x y := by
  have s := dual_size (G := G) m
  rw [h.middle_count.2,h.inner x m] at s
  obtain ⟨y,t⟩ := card_pos.mp (show 0 < (dual G (middle G S) x).card by omega)
  exact ⟨y,m,(mem_dual.mp t).1,(mem_dual.mp t).2.1.symm,(mem_dual.mp t).2.2⟩

theorem Floor20.out_two (h : Floor20 G S) (m : x ∈ middle G S) :
    (neighborsIn G (ringLow G S) x).card = 2 := by
  have sub : middle G S ⊆ S := fun _ i => (mem_middle.mp i).1
  have eq : neighborsIn G S x \ neighborsIn G (middle G S) x = neighborsIn G (ringLow G S) x := by
    ext i
    have inc : i ∈ ringLow G S → i ∈ S := by
      intro a
      obtain ⟨_,_,b⟩ := mem_biUnion.mp a
      exact (mem_cluster.mp b).1
    have off : G.Adj x i → i ∉ tops G S := fun e t => (h.middle_info m).2.2 i t e.symm
    simp only [mem_neighbors,mem_sdiff,mem_middle]
    tauto
  have subN : neighborsIn G (middle G S) x ⊆ neighborsIn G S x := filter_subset_filter _ sub
  rw [← eq,card_sdiff_of_subset subN,(h.middle_info m).2.1,h.inner x m]

theorem Floor20.side_one (h : Floor20 G S) (p : Opp G S v w) (g : Gap G S x y) :
    (neighborsIn G (cluster G S v ∪ cluster G S w) x).card = 1 := by
  have pos {a b} (q : Opp G S a b) :
      1 ≤ (neighborsIn G (cluster G S a ∪ cluster G S b) x).card := by
    rcases h.bridge q g with ⟨i,u,_,_,_,e,_⟩|⟨i,u,_,_,_,e,_⟩
    · exact card_pos.mpr ⟨i,mem_neighbors.mpr ⟨mem_union_left _ u,e⟩⟩
    exact card_pos.mpr ⟨i,mem_neighbors.mpr ⟨mem_union_right _ u,e⟩⟩
  obtain ⟨a,u,b,t,ne,no,av,aw,bv,bw,_⟩ := h.others p.left p.right p.ne p.no
  have dis := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨h.dis u p.left av,h.dis u p.right aw⟩,
     disjoint_union_right.mpr ⟨h.dis t p.left bv,h.dis t p.right bw⟩⟩
  have sub {r} (r' : r ∈ tops G S) : cluster G S r ⊆ ringLow G S :=
    fun _ m => mem_biUnion.mpr ⟨r,r',m⟩
  have sum := card_le_card (filter_subset_filter (G.Adj x)
    (union_subset (union_subset (sub u) (sub t)) (union_subset (sub p.left) (sub p.right))))
  rw [filter_union,card_union_of_disjoint
    ((dis.mono_left (filter_subset _ _)).mono_right (filter_subset _ _))] at sum
  have l := pos (show Opp G S a b from ⟨u,t,ne,no⟩)
  have r := pos p
  have e := h.out_two g.left
  unfold neighborsIn at *
  omega

theorem Floor20.hit_pair (h : Floor20 G S) (p : Opp G S v w) (g : Gap G S x y) :
    ∃ i ∈ cluster G S v, ∃ j ∈ cluster G S w, G.Adj i j ∧
      ∀ z ∈ cluster G S v ∪ cluster G S w, Hit G x y z ↔ z = i ∨ z = j := by
  have key {a b} (f : Opp G S a b) (s : Bridge G S a b x y) :
      ∃ i ∈ cluster G S a, ∃ j ∈ cluster G S b, G.Adj i j ∧
        ∀ z ∈ cluster G S a ∪ cluster G S b, Hit G x y z ↔ z = i ∨ z = j := by
    obtain ⟨i,r,j,t,e,xi,yj⟩ := s
    refine ⟨i,r,j,t,e,fun z m => ⟨?_,?_⟩⟩
    · rintro (l|l)
      · exact .inl (card_le_one_iff.mp (h.side_one f g).le (mem_neighbors.mpr ⟨m,l⟩)
          (mem_neighbors.mpr ⟨mem_union_left _ r,xi⟩))
      exact .inr (card_le_one_iff.mp (h.side_one f g.flip).le (mem_neighbors.mpr ⟨m,l⟩)
        (mem_neighbors.mpr ⟨mem_union_right _ t,yj⟩))
    rintro (rfl|rfl)
    · exact .inl xi
    · exact .inr yj
  rcases h.bridge p g with s|s
  · exact key p s
  obtain ⟨j,t,i,r,e,k⟩ := key p.flip s
  rw [union_comm] at k
  exact ⟨i,r,j,t,e.symm,fun z m => (k z m).trans or_comm⟩

theorem Floor20.hit_unique (h : Floor20 G S) (u : v ∈ tops G S) (g : Gap G S x y) :
    ∃ i ∈ cluster G S v, ∀ z ∈ cluster G S v, Hit G x y z ↔ z = i := by
  obtain ⟨w,p⟩ := h.mate u
  obtain ⟨i,a,j,b,_,eq⟩ := h.hit_pair p g
  refine ⟨i,a,fun z m => ?_⟩
  rw [eq z (mem_union_left _ m),or_iff_left]
  rintro rfl
  exact disjoint_left.mp (h.dis u p.right p.ne) m b

theorem Floor20.hit_across (h : Floor20 G S) (p : Opp G S v w) (g : Gap G S x y)
    (a : i ∈ cluster G S v) (b : j ∈ cluster G S w) (e : G.Adj i j)
    (f : Hit G x y i) : Hit G x y j := by
  obtain ⟨r,m,s,n,l,eq⟩ := h.hit_pair p g
  have ir := ((eq i (mem_union_left _ a)).mp f).resolve_right (fun t =>
    disjoint_left.mp (h.dis p.left p.right p.ne) (t ▸ a) n)
  subst r
  exact (eq j (mem_union_right _ b)).mpr (.inr ((h.paired p).eq a b n e l))

end Erdos151
