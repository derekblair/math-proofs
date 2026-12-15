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
    294 + (∑ z ∈ twice L, loss A L z) ≤ mass A (once L) + 4 * links A (once L) (blank L)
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
  rw [sum_const,smul_eq_mul,h.six_twice,q,sum_const,smul_eq_mul,h.six_twice,← mul_sum] at t
  have eq : (∑ z ∈ twice L, (neighborsIn A (blank L) z).card) = links A (blank L) (twice L) :=
    links_flip _ _ _
  rw [eq] at t
  have := h.extras
  omega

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
  have six : links A (blank L) (twice L) = 6 := by omega
  have none : ∑ z ∈ twice L, loss A L z = 0 := by omega
  have edge : ∃ x ∈ blank L, ∃ y ∈ blank L, A.Adj x y := by
    by_contra! no
    have i : Independent A (blank L) := fun _ _ u v => no _ u _ v
    have t := links_independent i
    rw [links_self] at t
    omega
  obtain ⟨x,m,y,u,e⟩ := edge
  have empty {i j} (a : i ∈ blank L) (b : j ∈ blank L) (ij : A.Adj i j) :
      (neighborsIn A (twice L) i).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w r
    obtain ⟨v,iw⟩ := mem_neighbors.mp r
    have le := single_le_sum (f := loss A L) (fun _ _ => Nat.zero_le _) v
    rw [none,loss,links] at le
    have t := single_le_sum (f := fun t => (neighborsIn A (blank L) t).card)
      (fun _ _ => Nat.zero_le _) (mem_neighbors.mpr ⟨a,iw.symm⟩ : i ∈ neighborsIn A (blank L) w)
    have := card_pos.mpr (show (neighborsIn A (blank L) i).Nonempty from
      ⟨j,mem_neighbors.mpr ⟨b,ij⟩⟩)
    omega
  have my := mem_erase.mpr ⟨e.ne.symm,u⟩
  have t := sum_le_sum (s := ((blank L).erase x).erase y)
    (fun _ m => h.spare (mem_erase.mp (mem_erase.mp m).2).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem my,card_erase_of_mem m,h.four] at t
  unfold links at six
  rw [← add_sum_erase _ _ m,← add_sum_erase _ _ my,empty m u e,empty u m e.symm] at six
  omega

theorem SmallSaturated34.reject_133 (t : SmallSaturated34)
    {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (many : 266 ≤ ∑ i, (X i).card) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have r := residual_of_layer ok
    exact ((Frozen.of_layer r ok).profile (t.long_rows ok) (r.mass_eq.symm ▸ many)).impossible.elim

end Erdos151
