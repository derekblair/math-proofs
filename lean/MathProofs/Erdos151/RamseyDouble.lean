import MathProofs.Erdos151.RamseyPairs

/-! Sum over all double labels. The two orientations of an ordered
pair of distinct marks are charged separately. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

theorem Frozen.sum_tags (L : Fin 34 → Finset (Fin 6))
    (f : Fin 34 → Fin 6 → ℕ) (T : Finset (Fin 34)) :
    (∑ z ∈ T, ∑ a ∈ L z, f z a) =
      ∑ a, ∑ z ∈ T.filter (fun z => a ∈ L z), f z a := by
  simp only [sum_filter]
  rw [sum_comm (s := univ)]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem Frozen.Profile.extras (h : Profile A L) :
    (∑ z ∈ twice L, ∑ a ∈ L z, ∑ b ∈ L z, extra A L a b) + 90 ≤ mass A (once L) := by
  have each (a : Fin 6) (_ : a ∈ (univ : Finset (Fin 6))) :
      (∑ z ∈ (twice L).filter (fun z => a ∈ L z), ∑ b ∈ L z, extra A L a b) + 15 ≤
        links A (group L a) (once L) := by
    rw [sum_tags L (fun _ b => extra A L a b)]
    have per (b : Fin 6) (_ : b ∈ (univ : Finset (Fin 6))) :
        (∑ _z ∈ ((twice L).filter (fun z => a ∈ L z)).filter (fun z => b ∈ L z),
          extra A L a b) + (if b ≠ a then 3 else 0) ≤ links A (group L a) (group L b) := by
      by_cases eq : b = a
      · subst b
        simp [extra,links_independent (h.private_part a).2]
      have ne := Ne.symm eq
      let T := ((twice L).filter (fun z => a ∈ L z)).filter (fun z => b ∈ L z)
      have lab (z) (m : z ∈ T) : L z = {a,b} := by
        obtain ⟨t,q⟩ := mem_filter.mp m
        obtain ⟨v,p⟩ := mem_filter.mp t
        have sub : ({a,b} : Finset (Fin 6)) ⊆ L z :=
          insert_subset p (singleton_subset_iff.mpr q)
        exact (eq_of_subset_of_card_le sub (by
          rw [(mem_filter.mp v).2,card_pair_eq_two_iff.mpr ne])).symm
      have small : T.card ≤ 1 := card_le_one_iff.mpr fun {z w} u v =>
        h.pair_unique (lab z u) (lab w v) ne
      have bd := Nat.mul_le_mul_right (extra A L a b) small
      rw [sum_const,smul_eq_mul,ite_eq_left eq]
      have := h.three ne
      unfold extra at *
      unfold T at bd
      omega
    have t := sum_le_sum per
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,filter_ne',card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at t
    rw [links_flip,once,links_groups (group_partition L)]
    exact t.trans_eq (sum_congr rfl fun _ _ => links_flip _ _ _)
  have r := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← links_groups (group_partition L)] at r
  rw [sum_tags L (fun z a => ∑ b ∈ L z, extra A L a b)]
  exact r

theorem Frozen.Profile.incidence (h : Profile A L) :
    294 + 2 * (∑ z ∈ twice L, loss A L z) ≤ mass A (once L) + 4 * links A (once L) (blank L)
      + 6 * mass A (blank L) + 6 * links A (blank L) (twice L) := by
  have q : (∑ z ∈ twice L, ∑ a ∈ L z, 2 * links A (group L a) (blank L)) =
      4 * links A (once L) (blank L) := by
    rw [sum_tags L (fun _ a => 2 * links A (group L a) (blank L)),once,
      links_groups (group_partition L),mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_const,smul_eq_mul,h.pair_count]
    omega
  have t := sum_le_sum (s := twice L) (fun _ u => h.charge u)
  simp only [sum_add_distrib] at t
  rw [sum_const,smul_eq_mul,h.six_twice,q,sum_const,smul_eq_mul,h.six_twice,← mul_sum,← mul_sum] at t
  have eq : (∑ z ∈ twice L, (neighborsIn A (blank L) z).card) = links A (blank L) (twice L) :=
    links_flip _ _ _
  rw [eq] at t
  have := h.extras
  omega

/-- Every incidence from a nonisolated blank to a double contributes
at least one unit to the loss. The other blanks each have two slots. -/
theorem Frozen.Profile.loss_bound (h : Profile A L) :
    ∃ u ≤ 4, mass A (blank L) ≤ u * (u - 1) ∧
      links A (blank L) (twice L) ≤ (4 - u) * 2 + ∑ z ∈ twice L, loss A L z := by
  let D := blank L
  let U := D.filter fun x => 0 < (neighborsIn A D x).card
  have sub : U ⊆ D := filter_subset _ _
  have size : D.card = 4 := h.four
  have part : D \ U ∪ U = D := sdiff_union_of_subset sub
  have dis : Disjoint (D \ U) U := sdiff_disjoint
  refine ⟨U.card,(card_le_card sub).trans size.le,?_,?_⟩
  · have b := links_add (G := A) (U := D) dis
    rw [part,links_self] at b
    have zero : links A (D \ U) D = 0 := by
      apply sum_eq_zero
      intro x m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact Nat.eq_zero_of_not_pos fun p => j (mem_filter.mpr ⟨i,p⟩)
    have each (x) (m : x ∈ U) : (neighborsIn A D x).card ≤ U.card - 1 := by
      have s : neighborsIn A D x ⊆ U.erase x := by
        intro y v
        obtain ⟨dy,e⟩ := mem_neighbors.mp v
        exact mem_erase.mpr ⟨e.ne.symm,mem_filter.mpr ⟨dy,card_pos.mpr
          ⟨x,mem_neighbors.mpr ⟨sub m,e.symm⟩⟩⟩⟩
      simpa only [card_erase_of_mem m] using card_le_card s
    have t := sum_le_sum each
    rw [sum_const,smul_eq_mul] at t
    rw [zero,zero_add] at b
    exact b.trans_le t
  · have b := links_add (G := A) (U := twice L) dis
    rw [part,links_flip A U] at b
    have cap := sum_le_sum (s := D \ U) (fun x m => h.spare (mem_sdiff.mp m).1)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,size] at cap
    have each (z) (_ : z ∈ twice L) : (neighborsIn A U z).card ≤ loss A L z := by
      have t := sum_le_sum (s := neighborsIn A U z) (fun x m =>
        (show 1 ≤ (neighborsIn A D x).card from (mem_filter.mp (mem_neighbors.mp m).1).2))
      rw [sum_const,smul_eq_mul,mul_one] at t
      exact t.trans (links_mono (filter_subset_filter _ sub))
    rw [show blank L = D from rfl,b]
    exact Nat.add_le_add cap (sum_le_sum each)

theorem Frozen.Profile.impossible (h : Profile A L) : False := by
  have b := h.blank_mass
  have p := h.private_mass
  have z := Thin.six_mass (h.thin.restrict (subset_univ (twice L))).tf h.six_twice
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.four] at low
  change 2 ≤ mass A (blank L) at low
  have hit : 24 ≤ links A (once L) (blank L) := by
    have t := sum_le_sum (s := blank L) (fun _ u => h.hits u)
    rw [sum_const,smul_eq_mul,h.four] at t
    rw [links_flip]
    exact t
  have charge := h.incidence
  obtain ⟨u,small,bound,chargeable⟩ := h.loss_bound
  interval_cases u <;> omega

theorem SmallSaturated34.reject_133 (t : SmallSaturated34)
    {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (many : 266 ≤ ∑ i, (X i).card) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have r := residual_of_layer ok
    exact ((Frozen.of_layer r ok).profile (t.long_rows ok) (r.mass_eq.symm ▸ many)).impossible.elim

end Erdos151
