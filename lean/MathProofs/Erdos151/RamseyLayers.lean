import MathProofs.Erdos151.RamseyCount

/-! Select a root by counting edges in the two layers. When there is
a deficient vertex we can choose one whose neighbors account for at
most half of the total deficiency. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {v x y w : V}

theorem degree_split (i : x ∈ dual G S v) :
    (neighborsIn G (dual G S v) x).card + (label G S v x).card =
      (neighborsIn G S x).card := by
  have dis : Disjoint (neighborsIn G (dual G S v) x) (label G S v x) :=
    disjoint_left.mpr fun _ a b =>
      (mem_dual.mp (mem_neighbors.mp a).1).2.2 (mem_label.mp b).2.1
  rw [← card_union_of_disjoint dis]
  congr 1
  ext z
  simp only [mem_union,mem_neighbors,mem_label,mem_dual]
  have ne : G.Adj x z → z ≠ v := by
    rintro e rfl
    exact (mem_dual.mp i).2.2 e.symm
  tauto

theorem Thin.mass_split (h : Thin G S k) (m : v ∈ S) :
    mass G (dual G S v) + 2 * rowsum G S v = mass G S := by
  have sub := insert_subset m (show neighborsIn G S v ⊆ S from filter_subset _ _)
  have out : v ∉ neighborsIn G S v := fun u => (mem_neighbors.mp u).2.ne rfl
  have a := sum_sdiff (f := fun x => (neighborsIn G S x).card) sub
  rw [sum_insert out] at a
  have b := sum_congr (s₁ := dual G S v) rfl (fun _ i => degree_split i)
  rw [sum_add_distrib] at b
  have c := h.cross m
  unfold mass rowsum dual at *
  omega

theorem mass_even [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ e : ℕ, mass G S = 2 * e := by
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have total := edge_count_twice (inside G S)
  have point (x : V) : (neighborsIn (inside G S) univ x).card =
      if x ∈ S then (neighborsIn G S x).card else 0 := by
    by_cases m : x ∈ S
    · rw [ite_eq_left m]
      congr 1
      ext i
      simp [mem_neighbors,inside,m,and_comm]
    · simp [neighborsIn,inside,m]
  simp_rw [point] at total
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at total
  exact ⟨_,total⟩

def Uniform (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ S, (neighborsIn G S x).card = k

theorem Uniform.count (reg : Uniform G S k) : mass G S = S.card * k := by
  unfold mass
  rw [sum_congr rfl reg,sum_const,smul_eq_mul]

theorem Uniform.rows (reg : Uniform G S k) (v : V) :
    rowsum G S v = (neighborsIn G S v).card * k := by
  unfold rowsum
  rw [sum_congr rfl (fun x m => reg x (mem_neighbors.mp m).1),sum_const,smul_eq_mul]

theorem Thin.outside (h : Thin G S k) (sub : T ⊆ S) :
    mass G S + T.card * k ≤ S.card * k + ∑ x ∈ T, (neighborsIn G S x).card := by
  have a := sum_sdiff (f := fun x => (neighborsIn G S x).card) sub
  have b := sum_le_sum (s := S \ T) (fun _ i => h.deg (mem_sdiff.mp i).1)
  have c := card_le_card sub
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.sub_mul] at b
  have := Nat.mul_le_mul_right k c
  unfold mass
  omega

theorem Thin.choose_root (h : Thin G S k) (irr : ¬ Uniform G S k) :
    ∃ v ∈ S, (neighborsIn G S v).card < k ∧
      mass G (dual G S v) + 2 * ((neighborsIn G S v).card * k) ≤ S.card * k := by
  unfold Uniform at irr
  push Not at irr
  obtain ⟨v,m,bad⟩ := irr
  have l := (h.deg m).lt_of_ne bad
  have a := h.mass_split m
  by_cases full : ∀ w ∈ neighborsIn G S v, (neighborsIn G S w).card = k
  · refine ⟨v,m,l,?_⟩
    have eq : rowsum G S v = (neighborsIn G S v).card * k := by
      unfold rowsum
      rw [sum_congr rfl full,sum_const,smul_eq_mul]
    have b := h.outside (empty_subset S)
    simp only [card_empty,zero_mul,add_zero,sum_empty] at b
    omega
  push Not at full
  obtain ⟨w,u,badw⟩ := full
  obtain ⟨n,vw⟩ := mem_neighbors.mp u
  have dis : Disjoint (neighborsIn G S v) (neighborsIn G S w) := by
    apply disjoint_left.mpr
    intro z x y
    exact h.tf m n (mem_neighbors.mp x).1 vw (mem_neighbors.mp x).2 (mem_neighbors.mp y).2
  have sub : neighborsIn G S v ∪ neighborsIn G S w ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b := h.outside sub
  rw [card_union_of_disjoint dis,sum_union dis,Nat.add_mul] at b
  have c := h.mass_split n
  by_cases ok : mass G (dual G S v) + 2 * ((neighborsIn G S v).card * k) ≤ S.card * k
  · exact ⟨v,m,l,ok⟩
  refine ⟨w,n,(h.deg n).lt_of_ne badw,?_⟩
  unfold rowsum at *
  omega

theorem Thin.excludes {r : ℕ} (h : Thin G S k) (a : RamseyOn S r (k + 1)) :
    S.card < r := by
  by_contra! big
  obtain ⟨U,m,n⟩ := exists_subset_card_eq big
  obtain ⟨I,i,s,f⟩ := a G h.tf U m n
  have := h.cap _ (i.trans m) f
  omega

theorem Thin.second_bound {r : ℕ} (h : Thin G S (k + 2)) (m : v ∈ S)
    (i : x ∈ dual G S v) (a : ∀ T : Finset V, RamseyOn T r (k + 1)) :
    S.card + (label G S v x).card ≤
      (neighborsIn G S v).card + (neighborsIn G S x).card + r + 1 := by
  have := ((h.away m).away i).excludes (a _)
  have b := degree_split i
  have c := dual_size (G := G) i
  have d := dual_size (G := G) m
  omega

end Erdos151
