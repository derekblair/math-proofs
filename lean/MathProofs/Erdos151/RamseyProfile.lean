import MathProofs.Erdos151.RamseyShift

/-! In the 133-edge case the six long rows must have length six.
Equality in the degree counts determines all the label sizes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

def Frozen.twice (L : Fin 34 → Finset (Fin 6)) := univ.filter fun i => (L i).card = 2
def Frozen.once (L : Fin 34 → Finset (Fin 6)) := univ.biUnion (group L)

theorem Frozen.mem_once {i : Fin 34} : i ∈ once L ↔ (L i).card = 1 := by
  simp [once,group,card_eq_one]

theorem Frozen.sum_rows (L : Fin 34 → Finset (Fin 6)) :
    ∑ a, (row L a).card = ∑ x, (L x).card := by
  unfold row
  simp only [card_filter]
  rw [sum_comm]
  simp

theorem Frozen.Rows.budget (h : Rows A L) :
    mass A univ + (∑ x, (L x).card) + (blank L).card ≤ 306 := by
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      (neighborsIn A univ x).card + (L x).card + (if (L x).card = 0 then 1 else 0) ≤ 9 := by
    have := h.degree x
    have := h.thin.deg (mem_univ x)
    split <;> omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at t
  exact t

structure Frozen.Profile (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6))
    : Prop extends Rows A L where
  four : (blank L).card = 4
  size : ∀ a, (group L a).card = 4
  six : ∀ a, (row L a).card = 6
  two : ∀ i, (L i).card ≤ 2
  high : 264 ≤ mass A univ

theorem Frozen.Rows.profile_of_counts (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (high : 264 ≤ mass A univ) (four : (blank L).card = 4)
    (count : ∑ a, (group L a).card = 24) (total : ∑ i, (L i).card = 36) : Profile A L := by
  refine ⟨h,four,?_,?_,?_,high⟩
  · intro a
    by_contra ne
    have t := sum_lt_sum (s := univ) (fun x _ => h.private_cap x)
      ⟨a,mem_univ _,lt_of_le_of_ne (h.private_cap a) ne⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
    omega
  · intro a
    by_contra ne
    have t := sum_lt_sum (s := univ) (fun x _ => long x)
      ⟨a,mem_univ _,lt_of_le_of_ne (long a) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at t
    omega
  · intro i
    by_contra! big
    have part : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (group L) :=
      fun _ _ _ _ e => groups_disjoint e
    have sz : (once L).card = 24 := (card_biUnion part).trans count
    have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
        2 ≤ (L x).card + (if (L x).card = 0 then 2 else 0) +
          if x ∈ once L then 1 else 0 := by
      simp only [mem_once]
      split <;> split <;> omega
    have t := sum_lt_sum each ⟨i,mem_univ _,by omega⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      ← sum_filter,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,univ_inter] at t
    unfold blank at four
    omega

theorem Frozen.Rows.profile (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (high : 266 ≤ mass A univ) : Profile A L := by
  have lo := sum_le_sum (s := univ) (fun a _ => long a)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at lo
  have up := sum_le_sum (s := univ) (fun a _ => h.private_cap a)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at up
  have b := h.budget
  have p := h.mass_private
  have four : (blank L).card = 4 := by omega
  have count : ∑ a, (group L a).card = 24 := by omega
  exact h.profile_of_counts long (by omega) four count (by omega)

theorem Frozen.Profile.partition (h : Profile A L) :
    univ = blank L ∪ twice L ∪ once L := by
  ext i
  have := h.two i
  simp only [mem_union,mem_once,blank,twice,mem_filter,mem_univ,true_and,true_iff]
  omega

theorem Frozen.parts (L : Fin 34 → Finset (Fin 6)) :
    Disjoint (blank L) (twice L) ∧ Disjoint (blank L ∪ twice L) (once L) := by
  constructor
  · apply disjoint_left.mpr
    intro x a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  · apply disjoint_left.mpr
    intro x a b
    have := mem_once.mp b
    rcases mem_union.mp a with m|m <;> have := (mem_filter.mp m).2 <;> omega

theorem Frozen.Profile.six_twice (h : Profile A L) : (twice L).card = 6 := by
  have t := congrArg card h.partition
  rw [card_union_of_disjoint (Frozen.parts L).2,card_union_of_disjoint (Frozen.parts L).1,h.four,
    card_univ,Fintype.card_fin] at t
  have part : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (group L) :=
    fun _ _ _ _ e => groups_disjoint e
  unfold once at t
  rw [card_biUnion part,sum_congr rfl (fun a _ => h.size a),sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  omega

theorem Frozen.Profile.pair_count (h : Profile A L) (a : Fin 6) :
    ((twice L).filter fun z => a ∈ L z).card = 2 := by
  let T := (twice L).filter fun z => a ∈ L z
  have eq : row L a = group L a ∪ T := by
    ext x
    simp only [row,group,T,twice,mem_filter,mem_union,mem_univ,true_and]
    constructor
    · intro m
      have := card_pos.mpr ⟨a,m⟩
      have := h.two x
      by_cases e : (L x).card = 2
      · exact .inr ⟨e,m⟩
      exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by rw [card_singleton]; omega)).symm
    · rintro (e|m)
      · rw [e]; exact mem_singleton_self _
      · exact m.2
  have dis : Disjoint (group L a) T := by
    apply disjoint_left.mpr
    intro x u v
    have t := (mem_filter.mp (mem_filter.mp v).1).2
    rw [(mem_filter.mp u).2,card_singleton] at t
    omega
  have t := h.six a
  rw [eq,card_union_of_disjoint dis,h.size] at t
  change T.card = 2
  omega

end Erdos151
