import MathProofs.Erdos151.RamseySquare

/-! Separate the four vertices with no high neighbor and consider
nonadjacent pairs among them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w x y : V}

def ringLow (G : SimpleGraph V) (S : Finset V) := (tops G S).biUnion (cluster G S)
def middle (G : SimpleGraph V) (S : Finset V) := (S \ tops G S) \ ringLow G S

theorem mem_middle : x ∈ middle G S ↔
    x ∈ S ∧ x ∉ tops G S ∧ x ∉ ringLow G S := by
  simp only [middle,mem_sdiff,and_assoc]

variable [Fintype V]

theorem Floor20.ring_size (h : Floor20 G S) (m : v ∈ tops G S) :
    (cluster G S v).card = 3 := by
  have := h.degree_high m
  have := h.square v m
  omega

theorem Floor20.middle_count (h : Floor20 G S) :
    (ringLow G S).card = 12 ∧ (middle G S).card = 4 := by
  have part : (↑(tops G S) : Set V).PairwiseDisjoint (cluster G S) :=
    fun _ m _ n d => h.dis m n d
  have cnt : (ringLow G S).card = 12 := by
    rw [ringLow,card_biUnion part,sum_congr rfl (fun _ m => h.ring_size m),
      sum_const,smul_eq_mul,h.four]
  have sub : ringLow G S ⊆ S \ tops G S := by
    intro x t
    obtain ⟨v,_,a⟩ := mem_biUnion.mp t
    obtain ⟨mx,_,d⟩ := mem_cluster.mp a
    exact mem_sdiff.mpr ⟨mx,fun i => by have := (mem_filter.mp i).2; omega⟩
  refine ⟨cnt,?_⟩
  rw [middle,card_sdiff_of_subset sub,card_sdiff_of_subset
    (show tops G S ⊆ S from filter_subset _ _),cnt,h.four,h.size]

theorem Floor20.middle_info (h : Floor20 G S) (m : x ∈ middle G S) :
    x ∈ S ∧ (neighborsIn G S x).card = 4 ∧ ∀ v ∈ tops G S, ¬ G.Adj v x := by
  obtain ⟨a,b,c⟩ := mem_middle.mp m
  have d : (neighborsIn G S x).card = 4 := by
    have t := h.thin.range20 h.size h.edges a
    by_contra ne
    exact b (mem_filter.mpr ⟨a,by omega⟩)
  exact ⟨a,d,fun v i e => c (mem_biUnion.mpr ⟨v,i,mem_cluster.mpr ⟨a,e,d⟩⟩)⟩

theorem Floor20.across (h : Floor20 G S) (m : v ∈ tops G S) :
    ∃ w ∈ tops G S, w ≠ v ∧ ¬ G.Adj v w := by
  have t := dual_size (G := G) m
  rw [h.four,h.square v m] at t
  obtain ⟨w,u⟩ := card_pos.mp (show 0 < (dual G (tops G S) v).card by omega)
  exact ⟨w,mem_dual.mp u⟩

theorem Floor20.others (h : Floor20 G S) (m : v ∈ tops G S) (n : w ∈ tops G S)
    (d : v ≠ w) (no : ¬ G.Adj v w) :
    ∃ a ∈ tops G S, ∃ b ∈ tops G S, a ≠ b ∧ ¬ G.Adj a b ∧
      a ≠ v ∧ a ≠ w ∧ b ≠ v ∧ b ≠ w ∧ tops G S = {v,w,a,b} := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (h.square v m)
  obtain ⟨p,e⟩ := mem_neighbors.mp (show a ∈ neighborsIn G (tops G S) v by rw [eq]; simp)
  obtain ⟨q,f⟩ := mem_neighbors.mp (show b ∈ neighborsIn G (tops G S) v by rw [eq]; simp)
  have aw : a ≠ w := by rintro rfl; contradiction
  have bw : b ≠ w := by rintro rfl; contradiction
  refine ⟨a,p,b,q,ab,h.thin.tf (mem_filter.mp m).1 (mem_filter.mp p).1
    (mem_filter.mp q).1 e f,e.ne.symm,aw,f.ne.symm,bw,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset m (insert_subset n (insert_subset p (singleton_subset_iff.mpr q))))
  rw [h.four,card_insert_of_notMem (by simp [d,e.ne,f.ne]),
    card_insert_of_notMem (by simp [aw.symm,bw.symm]),card_pair_eq_two_iff.mpr ab]

end Erdos151
