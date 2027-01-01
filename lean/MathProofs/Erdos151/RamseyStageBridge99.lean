import MathProofs.Erdos151.RamseyHigh99
import MathProofs.Erdos151.RamseyHigh96Bridge
import MathProofs.Erdos151.RamseySparse130

/-! The score-at-most-76 test needs a spanning map on the actual
54 or 55 entries. Combining this with the other staged tests isolates
the finite hypotheses for the long test at 129 and 130 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open ActiveCuts.RowMasks.CutSearch

theorem Copy67.of_stages (tests : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer
    (fun g => Positive97.Free99.Excluded g ∨ Positive97.Covered g)) : Copy67 := by
  intro lo hi X r v cut
  exact Rank99.copy tests r v cut

end Erdos151.MarkSums

namespace Erdos151.Window96
open ActiveCuts.RowMasks
open ActiveCuts.RowMasks.CutSearch
open Positive97 Slot

def actualAt (t : ℕ) (g : List ℕ) : Prop :=
  ∀ xs ∈ completions g 7 8 t, ∃ order, spans g xs order = true

abbrev actual := actualAt 54

theorem of_actual {t : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph (76+t) (76+t) X)
    (x : Fin 34) (cut : cut68 r.graph univ x) {g : List ℕ} {f : ℕ → Fin 34}
    (layout : Layout r.graph (dual r.graph univ x) g f) (pass : actualAt t g) : Contains34 X := by
  have m : mass r.graph univ = 2*(76+t) := r.mass_eq.trans (le_antisymm r.upper r.lower)
  obtain ⟨ws,p,nd,allW,enc,hit⟩ :=
    complete r.thin34 (mem_univ x) layout cut.1 (t := t) (by have := cut.2; omega)
  obtain ⟨order,test⟩ := pass _ hit
  let pos := fun i : Fin 34 => order.getD i.val root
  let F := fun i : Fin 34 => value x f ws (pos i)
  unfold spans at test
  have here (i : Fin 34) : i.val ∈ List.range base34.length :=
    List.mem_range.mpr (show i.val < 34 from i.isLt)
  have each (i : Fin 34) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test i.val (here i))
  have cells (i j : Fin 34) : (pos i = pos j → i.val = j.val) ∧
      (bitGraph 34 base34 i j = true → link g (ws.map p) (pos i) (pos j) = true) := by
    have z := List.all_eq_true.mp (each i).2 j.val (here j)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp z).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp z).2⟩
  have inj : Function.Injective F := by
    intro i j same
    exact Fin.ext ((cells i j).1 (injective layout nd allW (p := p)
      (a := pos i) (b := pos j) (each i).1 (each j).1 same))
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j edge
  exact (link_correct r.thin34 (mem_univ x) layout allW enc (a := pos i) (b := pos j)
    (each i).1 (each j).1).mp ((cells i j).2 edge)

theorem low_of_stages (tests : Rank99.Stages (Fin 34) 6 25 68 10 through76 actual) :
    Copy68At through76 := by
  intro X r x cut best
  have size := dual_size (G := r.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ x).card = 25 := by omega
  obtain ⟨g,pass,f,layout⟩ := Rank99.assemble tests (r.thin34.away (mem_univ x)) n cut.2 best
  exact of_actual (t := 54) r x cut layout pass

theorem sparse_of_stages
    (copy : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer
      (fun g => Free99.Excluded g ∨ Covered g))
    (small : Rank99.Stages (Fin 34) 6 25 68 10 through76 actual)
    (large : ∀ p ∈ above76, highStage p.1 p.2) : MarkSums.Sparse94 := by
  have yes := MarkSums.Copy67.of_stages copy
  have full := cover (low_of_stages small) (noHigh_of_stages large)
  apply MarkSums.Sparse130.reduce yes
  intro X r out L _ _ _ _ _ cuts
  have m : mass r.graph univ = 260 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have count := r.thin34.many_cuts68 (by simp) m (fun x _ => cuts x)
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (univ.filter (cut68 r.graph univ)).card by omega)
  have cut := (mem_filter.mp i).2
  have size := dual_size (G := r.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ x).card = 25 := by omega
  exact (out (full _ r x cut (Window95.at68_reduced (r.thin34.away (mem_univ x)) n cut.2))).elim

end Erdos151.Window96
