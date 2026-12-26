import MathProofs.Erdos151.RamseyLowPairs

/-! With five blanks, 22 private vertices and 39 marks, the total
positive weight is ten on seven vertices. Either there is a label
of size four, or exactly three vertices have weight two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Heavy

variable {A : SimpleGraph Point} {L : Point → Label}
  {D : Finset Point} {w : Point → ℕ} {a b c : Point}

namespace LowPairs

theorem load_add (out : a ∉ D) (x : Point) :
    load A w (insert a D) x = load A w D x + if A.Adj x a then w a else 0 := by
  unfold load neighborsIn
  rw [sum_filter,sum_filter,sum_insert out,add_comm]

/-- Inserting a vertex adds its incident products in both directions. -/
theorem total_add (out : a ∉ D) :
    total A w (insert a D) (insert a D) =
      total A w D D + 2 * (w a * load A w D a) := by
  have each (x) (_ : x ∈ D) :
      w x * load A w (insert a D) x =
      w x * load A w D x + w a * (if A.Adj a x then w x else 0) := by
    rw [load_add out]
    by_cases e : A.Adj a x
    · rw [if_pos e.symm,if_pos e,mul_add,mul_comm (w x) (w a)]
    simp only [if_neg (show ¬ A.Adj x a from fun i => e i.symm),if_neg e,mul_zero,add_zero]
  have no : ¬ A.Adj a a := fun e => e.ne rfl
  unfold total
  rw [sum_insert out,load_add out,if_neg no,add_zero,sum_congr rfl each,
    sum_add_distrib,← mul_sum,← sum_filter]
  change w a * load A w D a + ((∑ x ∈ D, w x * load A w D x) + w a * load A w D a) = _
  omega

theorem three_total (h : Thin A univ 8) (n : D.card = 4)
    (da : (neighborsIn A univ a).card ≤ 6) (db : (neighborsIn A univ b).card ≤ 6)
    (dc : (neighborsIn A univ c).card ≤ 6)
    (low : ∀ v ∈ D, (neighborsIn A univ v).card ≤ 7)
    (oa : a ∉ D) (ob : b ∉ D) (oc : c ∉ D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (one : ∀ x ∈ D, w x = 1) (wa : w a = 2) (wb : w b = 2) (wc : w c = 2) :
    total A w (insert a (insert b (insert c D))) (insert a (insert b (insert c D))) ≤ 42 := by
  have outA : a ∉ insert b (insert c D) := by simp [ab,ac,oa]
  have outB : b ∉ insert c D := by simp [bc,ob]
  have degree (x : Point) : load A w D x = (neighborsIn A D x).card := by
    rw [load,sum_congr rfl (fun y m => one y (mem_neighbors.mp m).1),
      sum_const,smul_eq_mul,mul_one]
  rw [total_add outA,total_add outB,total_add oc,unit_total one,
    load_add outB,load_add oc,load_add oc,degree a,degree b,degree c,wa,wb,wc]
  have := three_cost h n da db dc low oa ob oc ab ac bc
  omega

/-- A four-mark label leaves only two marks. Each has at least two
private vertices, leaving room for at most three copies of the pair. -/
theorem four_load_of_groups (h : Rows A L) (groups : ∀ i, 2 ≤ (group L i).card)
    (four : (L a).card = 4)
    (many : ∀ y ∈ D, 2 ≤ (L y).card) :
    load A (fun y => extra (L y).card) D a ≤ 3 := by
  let K : Label := univ \ L a
  let S := neighborsIn A D a
  have size : K.card = 2 := by
    unfold K
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
  obtain ⟨i,j⟩ := card_pos.mp (show 0 < K.card by omega)
  have same (x) (m : x ∈ S) : L x = K := by
    obtain ⟨u,e⟩ := mem_neighbors.mp m
    have sub : L x ⊆ K := fun _ k =>
      mem_sdiff.mpr ⟨mem_univ _,fun l => disjoint_left.mp (h.apart _ _ e) l k⟩
    have := many x u
    exact eq_of_subset_of_card_le sub (by omega)
  have := groups i
  have both (x) (m : x ∈ S ∪ group L i) : i ∈ L x ∧ L x ⊆ K := by
    rcases mem_union.mp m with u|u
    · rw [same x u]
      exact ⟨j,Subset.rfl⟩
    rw [(mem_filter.mp u).2]
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr j⟩
  have ind : Independent A (S ∪ group L i) :=
    (h.row_ind i).subset fun x m => mem_filter.mpr ⟨mem_univ _,(both x m).1⟩
  have sub : (S ∪ group L i).biUnion L ⊆ K := by
    intro b m
    obtain ⟨x,u,t⟩ := mem_biUnion.mp m
    exact (both x u).2 t
  have dis : Disjoint S (group L i) := by
    apply disjoint_left.mpr
    intro x m u
    have t := many x (mem_neighbors.mp m).1
    rw [(mem_filter.mp u).2,card_singleton] at t
    omega
  have cap := h.marks _ ind
  rw [card_union_of_disjoint dis] at cap
  have := card_le_card sub
  have one (x) (m : x ∈ S) : extra (L x).card = 1 := by
    rw [same x m,size,extra]
  change (∑ x ∈ S, extra (L x).card) ≤ 3
  rw [sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  omega

theorem four_load (h : Rows A L) (p : (once L).card = 22) (four : (L a).card = 4)
    (many : ∀ y ∈ D, 2 ≤ (L y).card) :
    load A (fun y => extra (L y).card) D a ≤ 3 := by
  refine four_load_of_groups h ?_ four many
  intro i
  have slots := sum_le_sum (s := univ.erase i) fun x _ => h.private_cap x
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at slots
  rw [private_total,← add_sum_erase _ _ (mem_univ i)] at p
  omega

theorem extra_support (L : Point → Label) :
    (supportOf (fun x => extra (L x).card)).card = 34 - ((blank L).card + (once L).card) := by
  have eq : supportOf (fun x => extra (L x).card) = univ \ (blank L ∪ once L) := by
    ext x
    simp only [supportOf,extra,blank,mem_filter,mem_univ,true_and,mem_sdiff,mem_union,mem_once]
    omega
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (parts L).2).1
  rw [eq,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,
    card_univ,Fintype.card_fin]

theorem seven (t : (blank L).card = 5) (p : (once L).card = 22) :
    (supportOf (fun x => extra (L x).card)).card = 7 := by
  rw [extra_support,t,p]

end LowPairs

set_option maxHeartbeats 1000000 in
theorem low_load22 (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 22)
    (s : (∑ x, (L x).card) = 39) : weighted A (fun x => extra (L x).card) ≤ 42 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  change weighted A w ≤ 42
  rw [← restrict_total]
  change total A w U U ≤ 42
  have size : U.card = 7 := LowPairs.seven t p
  have ten : (∑ x ∈ U, w x) = 10 := by
    have same : (∑ x ∈ U, w x) = ∑ x, w x := by
      apply sum_subset (subset_univ U)
      intro x _ n
      exact Nat.eq_zero_of_not_pos fun q => n (mem_filter.mpr ⟨mem_univ _,q⟩)
    rw [same]
    exact (extra_weight L).trans (by rw [s,t])
  have many (x) (m : x ∈ U) : 2 ≤ (L x).card := by
    have : 0 < (L x).card - 1 := (mem_filter.mp m).2
    omega
  by_cases big : ∃ x, 4 ≤ (L x).card
  · obtain ⟨x,m⟩ := big
    have four : (L x).card = 4 := by
      have := min_five h.thin x
      have := h.degree x
      omega
    have val : w x = 3 := by change (L x).card - 1 = 3; omega
    have i : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
    have count := add_sum_erase U w i
    have weight : (∑ y ∈ U.erase x, w y) = 7 := by omega
    have upper := LowPairs.square h.thin.tf w (U.erase x)
    rw [weight] at upper
    have small : load A w (U.erase x) x ≤ 3 :=
      LowPairs.four_load h p four fun y j => many y (mem_erase.mp j).2
    rw [← insert_erase i,LowPairs.total_add (notMem_erase _ _),val]
    omega
  push Not at big
  let T := U.filter fun x => w x = 2
  let D := U \ T
  have sub : T ⊆ U := filter_subset _ _
  have one (x) (i : x ∈ D) : w x = 1 := by
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    have ne : w x ≠ 2 := fun q => k (mem_filter.mpr ⟨j,q⟩)
    have := many x j
    have := big x
    change (L x).card - 1 ≠ 2 at ne
    change (L x).card - 1 = 1
    omega
  have two (x) (i : x ∈ T) : w x = 2 := (mem_filter.mp i).2
  have count : (∑ x ∈ D, w x) + (∑ x ∈ T, w x) = 10 := (sum_sdiff (f := w) sub).trans ten
  rw [sum_congr rfl one,sum_congr rfl two,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at count
  have both : D.card + T.card = U.card := card_sdiff_add_card_eq_card sub
  have n : D.card = 4 := by omega
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp (show T.card = 3 by omega)
  have deg (x) (i : x ∈ T) : (neighborsIn A univ x).card ≤ 6 := by
    have : (L x).card - 1 = 2 := two x i
    have := h.degree x
    omega
  have low (x) (i : x ∈ D) : (neighborsIn A univ x).card ≤ 7 := by
    have := many x (mem_sdiff.mp i).1
    have := h.degree x
    omega
  have out (x) (i : x ∈ T) : x ∉ D := fun j => (mem_sdiff.mp j).2 i
  have ma : a ∈ T := by rw [eq]; simp
  have mb : b ∈ T := by rw [eq]; simp
  have mc : c ∈ T := by rw [eq]; simp
  have cover : U = insert a (insert b (insert c D)) := by
    have split : D ∪ T = U := sdiff_union_of_subset sub
    rw [← split,eq]
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  rw [cover]
  exact LowPairs.three_total h.thin n (deg a ma) (deg b mb) (deg c mc) low
    (out a ma) (out b mb) (out c mc) ab ac bc one (two a ma) (two b mb) (two c mc)

end Erdos151.MarkSums
