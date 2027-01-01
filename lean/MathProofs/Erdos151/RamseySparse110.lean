import MathProofs.Erdos151.RamseyStages104
import MathProofs.Erdos151.RamseyTie105
import MathProofs.Erdos151.RamseyForceBudget

/-! At 25/68 use a single enlargement test for ambient sizes up to 131.
A surviving list may force a copy, or force all 56 possible entries.
The second outcome does not imply a copy at size 132. -/
open Finset
namespace Erdos151.Sparse110
open ActiveCuts.RowMasks ActiveCuts.RowMasks.CutSearch
open Positive97 CutFloor104

/-- The number 54 in Pairs has no effect: maximal rows have charge zero. -/
def Safe (g : List ℕ) : Prop :=
  ∀ xs ∈ Pairs g, respects g 7 xs = true → Support g xs ∨ costly g 7 55 xs = true

/-- The finite inputs needed outside the supplied catalogue are purely negative. -/
def Stages (catalogue : List {g // Safe g}) : Prop :=
  Tie105.Stages (Fin 34) 6 25 68 10 Window95.outer
    (fun g => spokeCheck 7 8 g = true ∨ Free99.Excluded g ∨ g ∈ catalogue.map Subtype.val)

noncomputable section
open scoped Classical

theorem transfer {e : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph e e X)
    {v : Fin 34} (cut : tight68 r.graph v) (hi : e ≤ 131)
    {g : List ℕ} {f : ℕ → Fin 34} (layout : Layout r.graph (dual r.graph univ v) g f)
    (safe : Safe g) : Contains34 X := by
  have h := r.thin34
  choose! z mem cover cost using row_choice h (mem_univ v) layout true
  let p := fun w => charged g 7 true (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows r.graph univ v g f bits := cover
  have sum : (∑ w ∈ neighborsIn r.graph univ v, (p w).size) = 0 :=
    sum_eq_zero fun _ _ => rfl
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p cut.1 sum
    (k := 7) (pool := (choices g true).map (charged g 7 true))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun _ _ => Nat.zero_le _) (disjoint_hits h (mem_univ v) layout enc)
  have pair : ws.map bits ∈ Pairs g := within_of_exact hit (Nat.zero_le _)
  rcases safe _ pair (respects_rows h (mem_univ v) layout enc nd allW) with yes|full
  · exact Support.copy r layout nd allW enc yes
  have budget : mass r.graph univ ≤ mass r.graph (dual r.graph univ v) + 2*(8+55) := by
    rw [r.mass_eq,cut.2]
    have := r.upper
    omega
  exact (within_forced h (mem_univ v) layout cut.1 budget enc nd allW full).elim

theorem test {catalogue : List {g // Safe g}} (stages : Stages catalogue)
    {e : ℕ} (hi : e ≤ 131) : Test68 e := by
  intro X r v cut
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  have h := r.thin34.away (mem_univ v)
  obtain ⟨g,p,f,layout⟩ := Tie105.assemble stages h n cut.2 (Window95.at68 h n cut.2)
  rcases p with early|no|listed
  · exact (not_lt_of_ge cut.1.ge (layout.spoke_bound r.thin34 (mem_univ v) early)).elim
  · exact transfer r cut hi layout fun xs m pass => (no xs m pass).elim
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp listed
  exact transfer r cut hi layout a.property

theorem both {catalogue : List {g // Safe g}} (stages : Stages catalogue) :
    Test68 130 ∧ Test68 131 := ⟨test stages (by decide), test stages le_rfl⟩

end
end Erdos151.Sparse110
