import MathProofs.Erdos151.RamseyForce

/-! Every nonneighbor in the middle requires a different first edge
to each side of the high square. This forces a second square. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {x y z i j v w : V}

theorem Floor20.single (h : Floor20 G S) (u : v ∈ tops G S)
    (m : i ∈ cluster G S v) (a : x ∈ middle G S) (b : y ∈ middle G S)
    (e : G.Adj x i) (f : G.Adj y i) : x = y := by
  by_contra ne
  have ax := (h.middle_info a).1
  have ay := (h.middle_info b).1
  have g : Gap G S x y := ⟨a,b,ne,h.thin.tf (cluster_sub _ _ _ m) ax ay e.symm f.symm⟩
  obtain ⟨w,p⟩ := h.mate u
  have only {r s} (d : r ∈ middle G S) (l : G.Adj r i) (k : s ∈ cluster G S v)
      (t : G.Adj r s) : s = i := by
    have diff : r ≠ v := fun eq => (mem_middle.mp d).2.1 (eq.symm ▸ u)
    exact card_le_one_iff.mp (h.scarce u (h.middle_info d).1 diff)
      (mem_neighbors.mpr ⟨k,t⟩) (mem_neighbors.mpr ⟨m,l⟩)
  rcases h.bridge p g with ⟨r,jr,s,js,k,l,t⟩|⟨s,js,r,jr,k,l,t⟩
  · have eq := only a e jr l
    exact h.thin.tf ay (cluster_sub _ _ _ m) (cluster_sub _ _ _ js) f t (eq ▸ k)
  · have eq := only b f jr t
    exact h.thin.tf ax (cluster_sub _ _ _ js) (cluster_sub _ _ _ m) l e (eq ▸ k)

theorem Floor20.unique_bridge (h : Floor20 G S) (p : Opp G S v w)
    (a : x ∈ middle G S) (b : y ∈ middle G S) (c : z ∈ middle G S)
    (s : Bridge G S v w x y) (t : Bridge G S v w x z) : y = z := by
  obtain ⟨i,u,j,l,e,f,g⟩ := s
  obtain ⟨k,r,m,d,hk,ak,cm⟩ := t
  have ne : x ≠ v := fun eq => (mem_middle.mp a).2.1 (eq.symm ▸ p.left)
  have ik := card_le_one_iff.mp (h.scarce p.left (h.middle_info a).1 ne)
    (mem_neighbors.mpr ⟨u,f⟩) (mem_neighbors.mpr ⟨r,ak⟩)
  subst k
  have jm := (h.paired p).eq u l d e hk
  subst m
  exact h.single p.right l b c g cm

theorem Floor20.middle_min (h : Floor20 G S) (a : x ∈ middle G S) :
    2 ≤ (neighborsIn G (middle G S) x).card := by
  obtain ⟨v,u⟩ := card_pos.mp (show 0 < (tops G S).card by rw [h.four]; decide)
  obtain ⟨w,p⟩ := h.mate u
  obtain ⟨r,l,s,d,rs,no,rv,rw',sv,sw,_⟩ := h.others p.left p.right p.ne p.no
  have q : Opp G S r s := ⟨l,d,rs,no⟩
  let D := dual G (middle G S) x
  have size := dual_size (G := G) a
  rw [h.middle_count.2] at size
  change D.card + _ + 1 = 4 at size
  by_contra! small
  have gaps {y} (t : y ∈ D) : Gap G S x y :=
    ⟨a,(mem_dual.mp t).1,(mem_dual.mp t).2.1.symm,(mem_dual.mp t).2.2⟩
  obtain ⟨y,my,z,mz,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have both {i j} (t : Opp G S i j) : ∃ k ∈ cluster G S i, G.Adj x k := by
    rcases h.bridge t (gaps my) with b|b
    · obtain ⟨k,m,_,_,_,e,_⟩ := b
      exact ⟨k,m,e⟩
    rcases h.bridge t (gaps mz) with c|c
    · obtain ⟨k,m,_,_,_,e,_⟩ := c
      exact ⟨k,m,e⟩
    exact (ne (h.unique_bridge t.flip a (gaps my).right (gaps mz).right b c)).elim
  obtain ⟨i,mi,ei⟩ := both p
  obtain ⟨j,mj,ej⟩ := both p.flip
  obtain ⟨k,mk,ek⟩ := both q
  obtain ⟨o,mo,eo⟩ := both q.flip
  have diff {v w i j} (m : v ∈ tops G S) (n : w ∈ tops G S) (nv : v ≠ w)
      (f : i ∈ cluster G S v) (g : j ∈ cluster G S w) : i ≠ j := by
    rintro rfl
    exact nv (h.unique m n f g)
  have four : ({i,j,k,o} : Finset V).card = 4 := by
    have ij := diff u p.right p.ne mi mj
    have ik := diff u l rv.symm mi mk
    have io := diff u d sv.symm mi mo
    have jk := diff p.right l rw'.symm mj mk
    have jo := diff p.right d sw.symm mj mo
    have ko := diff l d rs mk mo
    simp [ij,ik,io,jk,jo,ko]
  have sub : ({i,j,k,o} : Finset V) ⊆ neighborsIn G S x :=
    insert_subset (mem_neighbors.mpr ⟨cluster_sub _ _ _ mi,ei⟩)
      (insert_subset (mem_neighbors.mpr ⟨cluster_sub _ _ _ mj,ej⟩)
        (insert_subset (mem_neighbors.mpr ⟨cluster_sub _ _ _ mk,ek⟩)
          (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨cluster_sub _ _ _ mo,eo⟩))))
  have full := eq_of_subset_of_card_le sub (by rw [four,(h.middle_info a).2.1])
  have zero : (neighborsIn G (middle G S) x).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t mt
    obtain ⟨b,e⟩ := mem_neighbors.mp mt
    have mem : t ∈ neighborsIn G S x := mem_neighbors.mpr ⟨(h.middle_info b).1,e⟩
    rw [← full] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact disjoint_left.mp (cluster_middle u) mi b
    · exact disjoint_left.mp (cluster_middle p.right) mj b
    · exact disjoint_left.mp (cluster_middle l) mk b
    · exact disjoint_left.mp (cluster_middle d) mo b
  obtain ⟨b,t,c,bc,bt,tc,eq⟩ := card_eq_three.mp (show D.card = 3 by omega)
  have gb := gaps (show b ∈ D by rw [eq]; simp)
  have gt := gaps (show t ∈ D by rw [eq]; simp)
  have gc := gaps (show c ∈ D by rw [eq]; simp)
  have cut {i j} (f : Opp G S i j) {b t} (a' : Gap G S x b) (b' : Gap G S x t)
      (ne' : b ≠ t) (k' : Bridge G S i j x b) (l' : Bridge G S i j x t) : False :=
    ne' (h.unique_bridge f a a'.right b'.right k' l')
  rcases h.bridge p gb with g|g <;> rcases h.bridge p gt with m|m <;>
    rcases h.bridge p gc with n|n
  · exact cut p gb gt bc g m
  · exact cut p gb gt bc g m
  · exact cut p gb gc bt g n
  · exact cut p.flip gt gc tc m n
  · exact cut p gt gc tc m n
  · exact cut p.flip gb gc bt g n
  · exact cut p.flip gb gt bc g m
  · exact cut p.flip gb gt bc g m

end Erdos151
