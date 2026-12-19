import MathProofs.Erdos151.RamseyDouble

/-! When five labels are empty and every private group is full, all
degrees available at the empty vertices are spent on the private groups
and internal edges. A double label would then force too many incidences
in a thirteen-vertex subgraph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

theorem Frozen.Rows.blank_space (h : Rows A L) :
    mass A (blank L) + (∑ a, links A (blank L) (group L a)) +
      links A (blank L) (twice L) ≤ (blank L).card * 8 := by
  have b : Disjoint (blank L) (once L) :=
    (disjoint_union_left.mp (parts L).2).1
  have d : Disjoint (blank L ∪ once L) (twice L) :=
    disjoint_union_left.mpr ⟨(parts L).1,(disjoint_union_left.mp (parts L).2).2.symm⟩
  have t : links A (blank L ∪ once L ∪ twice L) (blank L) ≤ links A univ (blank L) :=
    links_mono (subset_univ _)
  rw [links_add d,links_add b,links_self,once,links_groups (group_partition L),
    links_flip A (twice L),links_flip A univ] at t
  have q := sum_le_sum (s := blank L) (fun x _ => h.thin.deg (mem_univ x))
  rw [sum_const,smul_eq_mul] at q
  simp_rw [links_flip A (blank L) (group L _)]
  exact t.trans q

theorem Frozen.Rows.five_blanks (h : Rows A L) (five : (blank L).card = 5)
    (full : ∀ a, (group L a).card = 4) : twice L = ∅ := by
  have budget := h.blank_space
  rw [five] at budget
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [five] at low
  change 4 ≤ mass A (blank L) at low
  have per (a) (_ : a ∈ (univ : Finset (Fin 6))) :
      6 ≤ links A (blank L) (group L a) := by
    obtain ⟨t,i⟩ := h.private_part a
    have r := t.into_maximum (full a) i (blank_disjoint L a)
    rw [five] at r
    unfold links
    omega
  have tot := sum_le_sum per
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at tot
  have tight (a) : links A (blank L) (group L a) = 6 := by
    by_contra ne
    have t := sum_lt_sum per ⟨a,mem_univ _,lt_of_le_of_ne (per a (mem_univ _)) (Ne.symm ne)⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
    omega
  apply eq_empty_iff_forall_notMem.mpr
  intro z m
  have zero : links A (twice L) (blank L) = 0 := by rw [links_flip]; omega
  have no (x) (v : x ∈ blank L) (e : A.Adj z x) : False := by
    have r := single_le_sum (f := fun y => (neighborsIn A (blank L) y).card)
      (fun _ _ => Nat.zero_le _) m
    have := card_pos.mpr (show (neighborsIn A (blank L) z).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨v,e⟩⟩)
    unfold links at zero
    omega
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp m).2
  have r := h.lower ne lab (Subset.refl _) no
  have ab := groups_disjoint (L := L) ne
  have d := disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩
  have each (x) (v : x ∈ blank L) :
      4 ≤ (neighborsIn A (blank L ∪ (group L a ∪ group L b)) x).card := by
    have p := mem_union_left (group L a ∪ group L b) v
    have := (r.away p).excludes (ramsey_four _)
    have sz := dual_size (G := A) p
    rw [card_union_of_disjoint d,card_union_of_disjoint ab,full,full,five] at sz
    omega
  have t := sum_le_sum each
  change (∑ _x ∈ blank L, 4) ≤ links A (blank L) _ at t
  rw [sum_const,smul_eq_mul,five,links_split d,links_self,links_split ab,tight,tight] at t
  omega

theorem Frozen.Rows.blank_five_bound (h : Rows A L) (five : (blank L).card = 5)
    (full : (once L).card = 24) : mass A univ ≤ 262 := by
  have no := h.five_blanks five (h.private_full full)
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      3 ≤ (L x).card + (if x ∈ blank L then 3 else 0) + if x ∈ once L then 2 else 0 := by
    have out : x ∉ twice L := by rw [no]; simp
    simp only [twice,blank,mem_filter,mem_univ,true_and,mem_once] at out ⊢
    split <;> split <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at t
  have := h.budget
  omega

theorem Frozen.Rows.at_least_three (h : Rows A L) (t : 18 + (rich L).card ≤ (once L).card)
    (a : Fin 6) : 3 ≤ (group L a).card := by
  by_contra! low
  have each (i) (_ : i ∈ (univ : Finset (Fin 6))) :
      (group L i).card ≤ 3 + if (group L i).card = 4 then 1 else 0 := by
    have := h.private_cap i
    split <;> omega
  have v := sum_lt_sum each ⟨a,mem_univ _,by omega⟩
  rw [← Frozen.private_total,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter] at v
  unfold rich at t
  omega

/-- For a group of three, apply the edge bound to the group together
with the blanks. For a full group use the private-neighbor bound. -/
theorem Frozen.Rows.blank_mixed (h : Rows A L)
    (all : ∀ a, 3 ≤ (group L a).card) :
    (rich L).card * (4 * (blank L).card - 8) + (6 - (rich L).card) *
      (2 * edgeFloor 4 ((blank L).card + 3) - mass A (blank L)) +
      2 * mass A (blank L) ≤ 16 * (blank L).card := by
  have each (i) (_ : i ∈ (univ : Finset (Fin 6))) :
      (if (group L i).card = 4 then 4 * (blank L).card - 8
        else 2 * edgeFloor 4 ((blank L).card + 3) - mass A (blank L)) ≤
        2 * links A (blank L) (group L i) := by
    obtain ⟨t,p⟩ := h.private_part i
    split
    · have := t.into_maximum ‹_› p (blank_disjoint _ _)
      unfold links
      omega
    · have g : (group L i).card = 3 := by have := h.private_cap i; have := all i; omega
      have d := blank_disjoint L i
      have b := (edge_bounds 4 (by decide) t).2
      rw [card_union_of_disjoint d,g,links_join d,← links_self A (group L i),
        links_independent p] at b
      omega
  have u := sum_le_sum each
  rw [← mul_sum,sum_ite,sum_const,sum_const,smul_eq_mul,smul_eq_mul,filter_not,
    card_sdiff_of_subset (filter_subset _ _),card_univ,Fintype.card_fin] at u
  have t := h.blank_space
  unfold rich
  omega

theorem Frozen.Rows.blank_many (h : Rows A L) (many : 6 ≤ (blank L).card) :
    (once L).card + (blank L).card ≤ 28 := by
  have cap := h.blanks.excludes (ramsey_four _)
  have low := (edge_bounds 3 (by decide) h.blanks).2
  have budget := h.blank_budget
  have p : (once L).card ≤ 18 + (rich L).card := by
    have each (i) (_ : i ∈ (univ : Finset (Fin 6))) :
        (group L i).card ≤ 3 + if (group L i).card = 4 then 1 else 0 := by
      have := h.private_cap i
      split <;> omega
    have t := sum_le_sum each
    rw [← Frozen.private_total,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      ← card_filter] at t
    exact t
  by_contra! big
  have r : (rich L).card + (blank L).card = 11 := by
    generalize (blank L).card = n at *
    interval_cases n <;>
      norm_num [edgeFloor,entry,coefficients,List.getD] at low <;> omega
  have mixed := h.blank_mixed (h.at_least_three (by omega))
  generalize (blank L).card = n at *
  generalize (rich L).card = m at *
  have l : 3 ≤ m := by omega
  have b : m ≤ 5 := by omega
  interval_cases n <;> interval_cases m <;>
    norm_num [edgeFloor,entry,coefficients,List.getD] at low mixed <;> omega

end Erdos151
