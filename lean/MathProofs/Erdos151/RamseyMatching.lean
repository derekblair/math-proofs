import MathProofs.Erdos151.RamseyTwenty

/-! The four high vertices at order twenty. Their neighborhoods among
the other sixteen vertices are disjoint. For a nonedge between high
vertices the two neighborhoods are joined by a perfect matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w x y : V}

structure Floor20 (G : SimpleGraph V) (S : Finset V) : Prop where
  thin : Thin G S 6
  size : S.card = 20
  edges : mass G S = 84

def tops (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => (neighborsIn G S x).card = 5

def cluster (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (neighborsIn G S v).filter fun x => (neighborsIn G S x).card = 4

theorem mem_cluster : x ∈ cluster G S v ↔ x ∈ S ∧ G.Adj v x ∧ (neighborsIn G S x).card = 4 := by
  simp [cluster,mem_neighbors,and_assoc]

variable [Fintype V]

theorem Floor20.count (h : Floor20 G S) {T} (sub : T ⊆ S) :
    (∑ v ∈ T, (neighborsIn G S v).card) = T.card * 4 + (T ∩ tops G S).card := by
  have each (x) (u : x ∈ T) : (neighborsIn G S x).card =
      4 + if x ∈ tops G S then 1 else 0 := by
    have := h.thin.range20 h.size h.edges (sub u)
    simp only [tops,mem_filter,sub u,true_and]
    split <;> omega
  rw [sum_congr rfl each,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter]

theorem Floor20.four (h : Floor20 G S) : (tops G S).card = 4 := by
  have t := h.count (Subset.refl S)
  rw [inter_eq_right.mpr (show tops G S ⊆ S from filter_subset _ _),h.size,← mass,h.edges] at t
  omega

theorem Floor20.local_count (h : Floor20 G S) (v) :
    rowsum G S v = (neighborsIn G S v).card * 4 + (neighborsIn G (tops G S) v).card := by
  have eq : neighborsIn G S v ∩ tops G S = neighborsIn G (tops G S) v := by
    ext x
    simp only [mem_inter,mem_neighbors,tops,mem_filter]
    tauto
  have t := h.count (show neighborsIn G S v ⊆ S from filter_subset _ _)
  rw [eq] at t
  exact t

theorem Floor20.degree_low (h : Floor20 G S) (m : x ∈ S) (d : (neighborsIn G S x).card = 4) :
    (neighborsIn G (tops G S) x).card ≤ 1 := by
  have l := h.thin.deletion_bound (by decide) m d
  rw [h.size,h.edges,h.local_count,d] at l
  change 50 + _ ≤ 84 at l
  omega

theorem Floor20.degree_high (h : Floor20 G S) (m : v ∈ tops G S) :
    (neighborsIn G (tops G S) v).card ≤ 2 ∧
      (cluster G S v).card + (neighborsIn G (tops G S) v).card = 5 := by
  obtain ⟨mv,d⟩ := mem_filter.mp m
  have l := h.thin.deletion_bound (by decide) mv d
  rw [h.size,h.edges,h.local_count,d] at l
  change 40 + _ ≤ 84 at l
  refine ⟨by omega,?_⟩
  have eq : (neighborsIn G S v).filter (fun x => ¬ (neighborsIn G S x).card = 4) =
      neighborsIn G (tops G S) v := by
    ext x
    simp only [mem_filter,mem_neighbors,tops]
    by_cases u : x ∈ S
    · have := h.thin.range20 h.size h.edges u
      simp only [u,true_and]
      exact ⟨fun ⟨e,t⟩ => ⟨by omega,e⟩,fun ⟨t,e⟩ => ⟨e,by omega⟩⟩
    simp [u]
  rw [← eq,cluster,card_filter_add_card_filter_not,d]

theorem Floor20.unique (h : Floor20 G S) (u : v ∈ tops G S) (t : w ∈ tops G S)
    (a : x ∈ cluster G S v) (b : x ∈ cluster G S w) : v = w := by
  obtain ⟨mx,e,d⟩ := mem_cluster.mp a
  exact card_le_one_iff.mp (h.degree_low mx d) (mem_neighbors.mpr ⟨u,e.symm⟩)
    (mem_neighbors.mpr ⟨t,(mem_cluster.mp b).2.1.symm⟩)

theorem Floor20.after (h : Floor20 G S) (u : v ∈ tops G S) (a : x ∈ cluster G S v)
    (b : y ∈ dual G S x) :
    3 + (label G S x y).card ≤ (neighborsIn G S y).card ∧
    (neighborsIn G S y).card ≤ 4 + (label G S x y).card := by
  obtain ⟨m,e,d⟩ := mem_cluster.mp a
  have one := card_pos.mpr (show (neighborsIn G (tops G S) x).Nonempty from
    ⟨v,mem_neighbors.mpr ⟨u,e.symm⟩⟩)
  have upper := h.degree_low m d
  have eq := h.thin.mass_split m
  rw [h.edges,h.local_count,d] at eq
  have n := dual_size (G := G) m
  rw [h.size,d] at n
  have := (h.thin.away m).range15 (by omega) (by omega) b
  have := degree_split b
  omega

theorem Floor20.scarce (h : Floor20 G S) (u : v ∈ tops G S) (m : y ∈ S)
    (ne : y ≠ v) : (neighborsIn G (cluster G S v) y).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x z a b
  obtain ⟨ax,ex⟩ := mem_neighbors.mp a
  obtain ⟨az,ez⟩ := mem_neighbors.mp b
  obtain ⟨mx,p,_⟩ := mem_cluster.mp ax
  obtain ⟨mz,q,d⟩ := mem_cluster.mp az
  by_contra diff
  have r : z ∈ dual G S x := mem_dual.mpr ⟨mz,Ne.symm diff,h.thin.tf m mx mz ex ez⟩
  have cap := (h.after u ax r).1
  exact ne (card_le_one_iff.mp (show (label G S x z).card ≤ 1 by omega)
    (mem_label.mpr ⟨m,ex.symm,ez.symm⟩)
    (mem_label.mpr ⟨(mem_filter.mp u).1,p.symm,q.symm⟩))

theorem Floor20.matching (h : Floor20 G S) (u : v ∈ tops G S) (t : w ∈ tops G S)
    (diff : v ≠ w) (no : ¬ G.Adj v w) (a : x ∈ cluster G S v) :
    (neighborsIn G (cluster G S w) x).card = 1 := by
  obtain ⟨mx,e,d⟩ := mem_cluster.mp a
  obtain ⟨mw,dw⟩ := mem_filter.mp t
  have r : w ∈ dual G S x := mem_dual.mpr ⟨mw,by rintro rfl; omega,fun adj =>
    diff (card_le_one_iff.mp (h.degree_low mx d)
      (mem_neighbors.mpr ⟨u,e.symm⟩) (mem_neighbors.mpr ⟨t,adj⟩))⟩
  have cap := (h.after u a r).2
  obtain ⟨y,b⟩ := card_pos.mp (show 0 < (label G S x w).card by omega)
  obtain ⟨my,xy,wy⟩ := mem_label.mp b
  have dy : (neighborsIn G S y).card = 4 := by
    have z := h.thin.range20 h.size h.edges my
    by_contra f
    have high : y ∈ tops G S := mem_filter.mpr ⟨my,by omega⟩
    have eq : v = y := card_le_one_iff.mp (h.degree_low mx d)
      (mem_neighbors.mpr ⟨u,e.symm⟩) (mem_neighbors.mpr ⟨high,xy⟩)
    exact no (eq.symm ▸ wy.symm)
  exact Nat.le_antisymm (h.scarce t mx (mem_dual.mp r).2.1.symm)
    (card_pos.mpr ⟨y,mem_neighbors.mpr ⟨mem_cluster.mpr ⟨my,wy,dy⟩,xy⟩⟩)

theorem Floor20.equal_nonedge (h : Floor20 G S) (u : v ∈ tops G S) (t : w ∈ tops G S)
    (diff : v ≠ w) (no : ¬ G.Adj v w) :
    (neighborsIn G (tops G S) v).card = (neighborsIn G (tops G S) w).card := by
  have eq := incidence_flip G (cluster G S v) (cluster G S w)
  rw [sum_congr rfl (fun _ a => h.matching u t diff no a),
    sum_congr rfl (fun _ a => h.matching t u diff.symm (fun e => no e.symm) a),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at eq
  have := h.degree_high u
  have := h.degree_high t
  omega

end Erdos151
