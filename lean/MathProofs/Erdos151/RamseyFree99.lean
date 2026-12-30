import MathProofs.Erdos151.RamseyCover98

/-! On enlarged rows the charge is zero. Use the full miss test
outside the five layouts without any assumption on the ambient mass.
This route does not import the order-34 edge floor. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Free99

def Excluded (g : List ℕ) : Prop :=
  ∀ xs ∈ Pairs g, respects g 7 xs ≠ true

open Peel98 in
theorem of_sweep {g keep : List ℕ} {tag : ℕ → ℕ} {ps : Peel98.Steps}
    (sig : ∀ x ∈ (rows g).map Prod.fst, signatureAt 7 x (largest g 7) = tag x)
    (order : arrange 25 (ps.map Prod.fst ++ keep) = (rows g).map Prod.fst)
    (ok : sweep tag keep ps = true)
    (rest : ∀ xs ∈ shortPairs g keep, respects g 7 xs ≠ true) : Excluded g :=
  fun xs m => rest xs (narrow sig order ok m)

theorem support {g : List ℕ} {outside : Family}
    (negative : ∀ t ∈ outside, Excluded t)
    (i : g ∈ outside ++ catalogue.map Prod.fst) :
    ∀ xs ∈ survivors g 7 8 54 true, Support g xs := by
  rcases List.mem_append.mp i with before|after
  · intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (negative g before xs m pass).elim
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp after
  exact (covered_of_listed m (List.all_eq_true.mp Peel98.positive _ m)).support

open scoped Classical in
theorem copy {outside : Family}
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : ∀ g ∈ outside, Excluded g)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧
      mass r.graph (dual r.graph univ v) = 134) : Contains34 X := by
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  obtain ⟨g,i,f,layout⟩ := known (r.thin34.away (mem_univ v)) (by omega) cut.2
  exact of_layout r layout cut.1 (support negative i)

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Free99
