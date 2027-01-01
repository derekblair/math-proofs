import MathProofs.Erdos151.RamseyContact

/-! Reserve the row with fewest private vertices. Bound the cost
of each other group by a linear function of its size. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {a : Fin 6}

theorem Frozen.Rows.missed (h : Rows A L) (i : Fin 6) :
    ∃ D ⊆ blank L, (blank L).card ≤ D.card + links A (blank L) (group L i) ∧
      ∀ I ⊆ D, Independent A I → I.card + (group L i).card ≤ 4 := by
  let D := (blank L).filter fun x => (neighborsIn A (group L i) x).card = 0
  have s : D ⊆ blank L := filter_subset _ _
  refine ⟨D,s,?_,?_⟩
  · have each (x) (_ : x ∈ blank L) :
        1 ≤ (if (neighborsIn A (group L i) x).card = 0 then 1 else 0) +
          (neighborsIn A (group L i) x).card := by split <;> omega
    have t := sum_le_sum each
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at t
    exact t
  · intro I sub ind
    have b := sub.trans s
    have dis := (blank_disjoint L i).mono_left b
    have no {x y} (u : x ∈ I) (v : y ∈ group L i) (e : A.Adj x y) : False := by
      have c := (mem_filter.mp (sub u)).2
      have := card_pos.mpr (show (neighborsIn A (group L i) x).Nonempty from
        ⟨y,mem_neighbors.mpr ⟨v,e⟩⟩)
      omega
    rw [← card_union_of_disjoint dis]
    obtain ⟨t,j⟩ := h.private_part i
    apply t.cap _ (union_subset_union b Subset.rfl)
    intro x y p q e
    rcases mem_union.mp p with u|u <;> rcases mem_union.mp q with v|v
    · exact ind u v e
    · exact no u v e
    · exact no v u e.symm
    · exact j u v e

theorem Frozen.Rows.miss_three (h : Rows A L) (g : (group L a).card = 3) :
    (blank L).card ≤ 2 + links A (blank L) (group L a) := by
  obtain ⟨D,s,n,cap⟩ := h.missed a
  by_contra! z
  obtain ⟨I,i,j,b⟩ := pair_of_three (h.blanks.restrict s).tf (by omega)
  have := cap I i b
  omega

theorem Frozen.Rows.miss_two (h : Rows A L) (g : (group L a).card = 2) :
    (blank L).card ≤ 5 + links A (blank L) (group L a) := by
  obtain ⟨D,s,n,cap⟩ := h.missed a
  by_contra! z
  obtain ⟨I,i,j,b⟩ := triple_of_six (h.blanks.restrict s).tf (by omega)
  have := cap I i b
  omega

theorem Frozen.Rows.affine_budget (h : Rows A L) (c : CoversBlanks A L)
    (a : Fin 6) (u v : ℕ)
    (line : ∀ i, i ≠ a → u * (group L i).card ≤ links A (blank L) (group L i) + v) :
    mass A (blank L) + (blank L).card + u * (once L).card ≤
      (blank L).card * 8 + 5 * v + u * (group L a).card := by
  have t := sum_le_sum (s := univ.erase a) fun i m => line i (mem_erase.mp m).1
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at t
  have eq := Frozen.private_total L
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  have := h.reserved c a
  rw [eq,mul_add]
  omega

theorem Frozen.small_group (p : (once L).card < 24) :
    ∃ a, (group L a).card ≤ 3 := by
  by_contra! all
  have t := sum_le_sum (s := univ) fun i _ => (show 4 ≤ (group L i).card from all i)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Frozen.private_total] at t
  omega

theorem Frozen.Rows.six_reserve (h : Rows A L) (c : CoversBlanks A L)
    (six : (blank L).card = 6) (a : Fin 6) : (once L).card ≤ 18 + (group L a).card := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [six] at low
  change 6 ≤ mass A (blank L) at low
  by_contra! many
  have high (i) (d : i ≠ a) : 3 ≤ (group L i).card := by
    have m : i ∈ univ.erase a := mem_erase.mpr ⟨d,mem_univ _⟩
    have u := sum_le_sum (s := (univ.erase a).erase i) fun j _ => h.private_cap j
    rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at u
    rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ m] at many
    omega
  by_cases eq : mass A (blank L) = 6
  · have line (i) (d : i ≠ a) :
        3 * (group L i).card ≤ links A (blank L) (group L i) + 4 := by
      have t := high i d
      have u := h.private_cap i
      by_cases f : (group L i).card = 4
      · have := h.full_contacts f
        omega
      rcases h.three_contacts (show (group L i).card = 3 by omega) with n|⟨x,m,k⟩
      · omega
      have s := mass_erase A m
      rw [eq] at s
      have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
          (blank L) x = (blank L).erase x := by ext; simp only [mem_erase]
      rw [same] at s
      have y := (edge_bounds 3 (by decide) (h.blanks.restrict (erase_subset x _))).2
      rw [card_erase_of_mem m,six] at y
      change 4 ≤ mass A ((blank L).erase x) at y
      omega
    have := h.affine_budget c a 3 4 line
    omega
  · have line (i) (d : i ≠ a) :
        4 * (group L i).card ≤ links A (blank L) (group L i) + 8 := by
      have t := high i d
      have u := h.private_cap i
      by_cases f : (group L i).card = 4
      · have := h.full_contacts f
        omega
      have := h.miss_three (show (group L i).card = 3 by omega)
      omega
    have := h.affine_budget c a 4 8 line
    omega

theorem Frozen.Rows.seven_line (h : Rows A L) (seven : (blank L).card = 7) (i) :
    5 * (group L i).card ≤ links A (blank L) (group L i) + 10 := by
  have u := h.private_cap i
  by_cases f : (group L i).card = 4
  · have := h.full_contacts f
    omega
  by_cases g : (group L i).card = 3
  · have := h.miss_three g
    omega
  omega

theorem Frozen.Rows.seven_reserve (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) (a : Fin 6) : (once L).card ≤ 17 + (group L a).card := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [seven] at low
  change 12 ≤ mass A (blank L) at low
  have line (i) (_ : i ≠ a) := h.seven_line seven i
  have := h.affine_budget c a 5 10 line
  omega

theorem Frozen.Rows.eight_line (h : Rows A L) (eight : (blank L).card = 8) (i) :
    4 * (group L i).card ≤ links A (blank L) (group L i) + 5 := by
  have u := h.private_cap i
  by_cases f : (group L i).card = 4
  · have := h.full_contacts f
    omega
  by_cases g : (group L i).card = 3
  · rcases h.three_contacts g with n|⟨x,m,k⟩
    · omega
    have := h.blanks.deg m
    omega
  by_cases k : (group L i).card = 2
  · have := h.miss_two k
    omega
  omega

theorem Frozen.Rows.eight_reserve (h : Rows A L) (c : CoversBlanks A L)
    (eight : (blank L).card = 8) (a : Fin 6) : (once L).card ≤ 15 + (group L a).card := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [eight] at low
  change 20 ≤ mass A (blank L) at low
  have := h.affine_budget c a 4 5 (fun i _ => h.eight_line eight i)
  omega

end Erdos151
