import MathProofs.Erdos151.RamseyBridge

/-! The two spare incidences at one unmarked vertex lead to marked
vertices. On the other hand, the spare incidence at a marked vertex
leads to an unmarked vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {x y z i j v w a b : V}

theorem Floor20.to_mark (h : Floor20 G S) (p : Opp G S v w)
    (m : i ∈ cluster G S v) (dark : i ∉ lit G S)
    (many : 2 ≤ (neighborsIn G (lit G S) i).card)
    (u : a ∈ tops G S) (av : a ≠ v) (aw : a ≠ w)
    (l : z ∈ cluster G S a) (e : G.Adj i z) : Marked G S z := by
  obtain ⟨j,n,f⟩ := (h.paired p).next m
  have un : j ∉ lit G S := fun q => dark (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨v,p.left,m⟩,h.mark_across p.flip n m f.symm (mem_filter.mp q).2⟩)
  have vn : v ∉ lit G S := by
    intro q
    obtain ⟨_,_,c⟩ := mem_biUnion.mp (mem_filter.mp q).1
    have := (mem_cluster.mp c).2.2
    have := (mem_filter.mp p.left).2
    omega
  have jv := (h.off p.left p.right p.ne n).1
  have sub : lit G S ⊆ S := by
    intro r t
    obtain ⟨_,_,c⟩ := mem_biUnion.mp (mem_filter.mp t).1
    exact (mem_cluster.mp c).1
  let B := neighborsIn G (lit G S) i
  have wide : insert v (insert j B) ⊆ neighborsIn G S i :=
    insert_subset (mem_neighbors.mpr ⟨(mem_filter.mp p.left).1,(mem_cluster.mp m).2.1.symm⟩)
      (insert_subset (mem_neighbors.mpr ⟨cluster_sub _ _ _ n,f⟩) (filter_subset_filter _ sub))
  have eq := eq_of_subset_of_card_le wide (by
    rw [(mem_cluster.mp m).2.2,card_insert_of_notMem (show v ∉ insert j B from fun t =>
      (mem_insert.mp t).elim jv.symm (fun r => vn (mem_neighbors.mp r).1)),
      card_insert_of_notMem (show j ∉ B from fun t => un (mem_neighbors.mp t).1)]
    unfold B; omega)
  have t : z ∈ neighborsIn G S i := mem_neighbors.mpr ⟨cluster_sub _ _ _ l,e⟩
  rw [← eq] at t
  have zv := (h.off p.left u av.symm l).1
  have zj : z ≠ j := by rintro rfl; exact aw (h.unique u p.right l n)
  have k := (mem_insert.mp ((mem_insert.mp t).resolve_left zv)).resolve_left zj
  exact (mem_filter.mp (mem_neighbors.mp k).1).2

theorem Floor20.to_unmarked (h : Floor20 G S) (p : Opp G S v w)
    (m : i ∈ cluster G S v) (litI : Marked G S i)
    (u : a ∈ tops G S) (aw : a ≠ w)
    (l : z ∈ cluster G S a) (e : G.Adj i z) : ¬ Marked G S z := by
  intro f
  obtain ⟨x,mx,t⟩ := litI
  obtain ⟨r,q,d⟩ := h.same_side p.left m mx t (mem_biUnion.mpr ⟨a,u,l⟩) e f
  have size := dual_size (G := G) p.left
  rw [h.four,h.square _ p.left] at size
  have eq := card_le_one_iff.mp (show (dual G (tops G S) v).card ≤ 1 by omega)
    (mem_dual.mpr ⟨q.right,q.ne.symm,q.no⟩) (mem_dual.mpr ⟨p.right,p.ne.symm,p.no⟩)
  exact aw ((h.unique u q.right l d).trans eq)

theorem Floor20.select_two (h : Floor20 G S) (u : v ∈ tops G S) :
    ∃ x y, Gap G S x y ∧ ∃ j ∈ cluster G S v, Marked G S j ∧ ¬ Hit G x y j := by
  obtain ⟨r,m⟩ := card_pos.mp (show 0 < (middle G S).card by rw [h.middle_count.2]; decide)
  obtain ⟨s,g⟩ := h.gap m
  obtain ⟨j,a,eq⟩ := h.hit_unique u g
  have litJ := Hit.marked g ((eq j a).mpr rfl)
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < (middle G S \ ({r,s} : Finset V)).card by
    rw [card_sdiff_of_subset (insert_subset g.left (singleton_subset_iff.mpr g.right)),
      h.middle_count.2,card_pair_eq_two_iff.mpr g.ne]; decide)
  obtain ⟨mx,no⟩ := mem_sdiff.mp t
  obtain ⟨y,f⟩ := h.gap mx
  refine ⟨x,y,f,j,a,litJ,?_⟩
  have dis : y ∉ ({r,s} : Finset V) := by
    intro b
    have same {z l} (q : Gap G S z l) (e : y = z) : x = l := by
      subst z
      have size := dual_size (G := G) f.right
      rw [h.middle_count.2,h.inner _ f.right] at size
      exact card_le_one_iff.mp (show (dual G (middle G S) y).card ≤ 1 by omega)
        (mem_dual.mpr ⟨f.left,f.ne,f.flip.no⟩) (mem_dual.mpr ⟨q.right,q.ne.symm,q.no⟩)
    simp only [mem_insert,mem_singleton] at no b
    exact no (b.elim (fun e => .inr (same g e)) (fun e => .inl (same g.flip e)))
  obtain ⟨z,mz,e⟩ := litJ
  have inside : z ∈ ({r,s} : Finset V) := by
    rcases (eq j a).mpr rfl with l|l
    · rw [h.single u a mz g.left e l]; simp
    rw [h.single u a mz g.right e l]; simp
  rintro (k|k)
  · exact no (h.single u a mz f.left e k ▸ inside)
  exact dis (h.single u a mz f.right e k ▸ inside)

def leftOver (G : SimpleGraph V) (S : Finset V) (x y v : V) :=
  (cluster G S v).filter fun i => ¬ Hit G x y i

theorem Floor20.left_two (h : Floor20 G S) (u : v ∈ tops G S) (g : Gap G S x y) :
    (leftOver G S x y v).card = 2 := by
  obtain ⟨i,a,t⟩ := h.hit_unique u g
  have eq : leftOver G S x y v = (cluster G S v).erase i := by
    ext z
    simp only [leftOver,mem_filter,mem_erase]
    by_cases m : z ∈ cluster G S v
    · simp only [t z m,m,true_and,and_true]
    simp [m]
  rw [eq,card_erase_of_mem a,h.ring_size u]

theorem Floor20.left_matching (h : Floor20 G S) (p : Opp G S v w) (g : Gap G S x y) :
    Paired G (leftOver G S x y v) (leftOver G S x y w) := by
  intro i m
  obtain ⟨a,no⟩ := mem_filter.mp m
  obtain ⟨j,b,e⟩ := (h.paired p).next a
  have sub : leftOver G S x y w ⊆ cluster G S w := filter_subset _ _
  have high : neighborsIn G (leftOver G S x y w) i ⊆ neighborsIn G (cluster G S w) i :=
    filter_subset_filter _ sub
  exact Nat.le_antisymm ((card_le_card high).trans (h.paired p i a).le)
    (card_pos.mpr ⟨j,mem_neighbors.mpr ⟨mem_filter.mpr
      ⟨b,fun t => no (h.hit_across p.flip g b a e.symm t)⟩,e⟩⟩)

end Erdos151
