import MathProofs.Erdos151.RamseyRank99
import MathProofs.Erdos151.RamseyForcedScreen

/-! An unrestricted 25/67 certificate. First exclude each reserved
mask by testing the seven remaining positions, with the reserved
mask itself still available. Only then remove all the reserved masks
and test a short list of independent sets on the surviving packs. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Guard100
open PackedCuts.Local

def trial (g banned : Graph) (tests : List (ℕ × ℕ)) :=
  let pool := ((choices g true).map (charged g 7 true)).filter fun x => !banned.contains x.bits
  (within 8 54 pool).filter (passes tests 7)

theorem excluded {g : Graph} (banned : Graph) (tests : List (ℕ × ℕ))
    (guards : banned.all (extraCheckFor 7 6 g) = true)
    (valid : validTests g tests = true)
    (empty : trial g banned tests = []) : Free99.Excluded g := by
  intro xs m pass
  have live : xs ∈ survivors g 7 8 54 true := List.mem_filter.mpr ⟨m,pass⟩
  suffices xs ∈ trial g banned tests by rw [empty] at this; exact List.not_mem_nil this
  apply List.mem_filter.mpr
  constructor
  · apply within_shrink m
    intro p i j
    refine List.mem_filter.mpr ⟨i,?_⟩
    have absent : p.bits ∉ banned := fun h =>
      extra_absent_for (cap := 6) (d := 7) (List.all_eq_true.mp guards _ h) live j
    simp [absent]
  · apply List.all_eq_true.mpr
    intro z j
    exact List.all_eq_true.mp pass z (of_decide_eq_true (List.all_eq_true.mp valid z j))

/-- A table can also be rejected directly by the pair test on the
maximal rows. This saves computing all independent subsets. -/
abbrev Settled (g : Graph) : Prop :=
  spokeCheck 7 8 g = true ∨ Free99.Excluded g ∨ Covered g

theorem positive {g : Graph} (mem : g ∈ catalogue.map Prod.fst) : Settled g := by
  obtain ⟨c,i,rfl⟩ := List.mem_map.mp mem
  exact .inr (.inr (covered_of_listed i (List.all_eq_true.mp Peel98.positive _ i)))

open scoped Classical in
theorem copy (tests : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer Settled)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧
      mass r.graph (dual r.graph univ v) = 134) : Contains34 X := by
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  have h := r.thin34.away (mem_univ v)
  obtain ⟨g,p,f,layout⟩ := Rank99.assemble tests h n cut.2 (Window94.at67 h n cut.2)
  rcases p with early|no|yes
  · exact (not_lt_of_ge cut.1.ge (layout.spoke_bound r.thin34 (mem_univ v) early)).elim
  · apply of_layout r layout cut.1
    intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (no xs m pass).elim
  exact of_layout r layout cut.1 yes.support

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Guard100
