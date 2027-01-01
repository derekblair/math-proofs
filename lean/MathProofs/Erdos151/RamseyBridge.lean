import MathProofs.Erdos151.RamseyMarked

/-! Each marked vertex has one free incident edge after accounting
for its high neighbor, its partner and its middle neighbor. That
edge goes to an unmarked cluster vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {x y z i j v w : V}

theorem Floor20.mark_across (h : Floor20 G S) (p : Opp G S v w)
    (a : i ∈ cluster G S v) (b : j ∈ cluster G S w) (e : G.Adj i j)
    (m : Marked G S i) : Marked G S j := by
  obtain ⟨x,mx,t⟩ := m
  obtain ⟨y,g⟩ := h.gap mx
  exact Hit.marked g (h.hit_across p g a b e (.inl t))

theorem Floor20.same_side (h : Floor20 G S) (u : v ∈ tops G S)
    (m : i ∈ cluster G S v) (x' : x ∈ middle G S) (e : G.Adj x i)
    (b : j ∈ ringLow G S) (f : G.Adj i j) (mj : Marked G S j) :
    ∃ w, Opp G S v w ∧ j ∈ cluster G S w := by
  obtain ⟨y,my,t⟩ := mj
  have mi := cluster_sub _ _ _ m
  obtain ⟨r,d,l⟩ := mem_biUnion.mp b
  have sj := cluster_sub _ _ _ l
  have mx := (h.middle_info x').1
  obtain ⟨sy,dy,_⟩ := h.middle_info my
  have ne : x ≠ y := by
    rintro rfl
    exact h.thin.tf mx mi sj e t f
  have iy : ¬ G.Adj i y := h.thin.tf sj mi sy f.symm t.symm
  have iy' : i ≠ y := fun k => disjoint_left.mp (cluster_middle u) (k ▸ m) my
  have q : y ∈ dual G S i := mem_dual.mpr ⟨sy,iy'.symm,iy⟩
  have cap := (h.after u m q).1
  have uniq : ∀ k ∈ S, G.Adj i k → G.Adj y k → k = j := by
    intro k sk ik yk
    exact card_le_one_iff.mp (show (label G S i y).card ≤ 1 by omega)
      (mem_label.mpr ⟨sk,ik,yk⟩) (mem_label.mpr ⟨sj,f,t⟩)
  have no : ¬ G.Adj x y := fun xy => disjoint_left.mp (cluster_middle d)
    ((uniq x mx e.symm xy.symm).symm ▸ l) x'
  obtain ⟨w,p⟩ := h.mate u
  obtain ⟨k,a,ik⟩ := (h.paired p).next m
  have hit := h.hit_across p (show Gap G S x y from ⟨x',my,ne,no⟩) m a ik (.inl e)
  have yk : G.Adj y k := Or.resolve_left hit (h.thin.tf mi mx (cluster_sub _ _ _ a) e.symm ik)
  exact ⟨w,p,uniq k (cluster_sub _ _ _ a) ik yk ▸ a⟩

def lit (G : SimpleGraph V) (S : Finset V) := (ringLow G S).filter (Marked G S)
def unlit (G : SimpleGraph V) (S : Finset V) := (ringLow G S) \ lit G S

theorem Floor20.lit_count (h : Floor20 G S) :
    (lit G S).card = 8 ∧ (unlit G S).card = 4 := by
  have each (i) (a : i ∈ ringLow G S) :
      (neighborsIn G (middle G S) i).card = if Marked G S i then 1 else 0 := by
    obtain ⟨v,u,m⟩ := mem_biUnion.mp a
    split
    · rename_i marked
      obtain ⟨x,mx,e⟩ := marked
      have eq : neighborsIn G (middle G S) i = {x} := by
        ext y
        rw [mem_neighbors,mem_singleton]
        exact ⟨fun ⟨my,t⟩ => h.single u m my mx t.symm e,by rintro rfl; exact ⟨mx,e.symm⟩⟩
      rw [eq,card_singleton]
    · rename_i no
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y r =>
        no ⟨y,(mem_neighbors.mp r).1,(mem_neighbors.mp r).2.symm⟩)
  have t := incidence_flip G (ringLow G S) (middle G S)
  rw [sum_congr rfl each,← card_filter,sum_congr rfl (fun _ a => h.out_two a),
    sum_const,smul_eq_mul,h.middle_count.2] at t
  change (lit G S).card = 4 * 2 at t
  rw [unlit,card_sdiff_of_subset (show lit G S ⊆ ringLow G S from filter_subset _ _),
    h.middle_count.1,t]
  decide

theorem Floor20.drop (h : Floor20 G S) (u : v ∈ tops G S) (a : i ∈ cluster G S v)
    (e : G.Adj i j) (ne : j ≠ v) : j ∉ tops G S :=
  fun t => (h.off t u ne a).2 e.symm

theorem Floor20.spare (h : Floor20 G S) (m : i ∈ lit G S) :
    1 ≤ (neighborsIn G (unlit G S) i).card := by
  obtain ⟨b,x,mx,e⟩ := mem_filter.mp m
  obtain ⟨v,u,a⟩ := mem_biUnion.mp b
  obtain ⟨w,p⟩ := h.mate u
  obtain ⟨k,n,f⟩ := (h.paired p).next a
  have many : ¬ neighborsIn G S i ⊆ {v,x,k} := by
    intro sub
    have t := card_le_card sub
    rw [(mem_cluster.mp a).2.2] at t
    have c := card_insert_le v ({x,k} : Finset V)
    have d := card_insert_le x ({k} : Finset V)
    rw [card_singleton] at d
    omega
  obtain ⟨j,t,off⟩ := not_subset.mp many
  simp only [mem_insert,mem_singleton,not_or] at off
  obtain ⟨sj,ij⟩ := mem_neighbors.mp t
  have mid : j ∉ middle G S := fun d => off.2.1 (h.single u a d mx ij.symm e)
  have r : j ∈ ringLow G S := by
    by_contra no
    exact mid (mem_middle.mpr ⟨sj,h.drop u a ij off.1,no⟩)
  have none : j ∉ lit G S := by
    intro mj
    obtain ⟨w',q,l⟩ := h.same_side u a mx e r ij (mem_filter.mp mj).2
    have ww : w' = w := by
      have size := dual_size (G := G) u
      rw [h.four,h.square _ u] at size
      exact card_le_one_iff.mp (show (dual G (tops G S) v).card ≤ 1 by omega)
        (mem_dual.mpr ⟨q.right,q.ne.symm,q.no⟩) (mem_dual.mpr ⟨p.right,p.ne.symm,p.no⟩)
    subst w'
    exact off.2.2 ((h.paired p).eq a l n ij f)
  exact card_pos.mpr ⟨j,mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨r,none⟩,ij⟩⟩

theorem Floor20.free_slot (h : Floor20 G S) :
    ∃ i ∈ unlit G S, 2 ≤ (neighborsIn G (lit G S) i).card := by
  by_contra! none
  have t := sum_le_sum (s := lit G S) fun _ a => h.spare a
  have l := sum_le_sum (s := unlit G S) fun i m =>
    show (neighborsIn G (lit G S) i).card ≤ 1 by have := none i m; omega
  rw [sum_const,smul_eq_mul,h.lit_count.1,incidence_flip] at t
  rw [sum_const,smul_eq_mul,h.lit_count.2] at l
  omega

end Erdos151
