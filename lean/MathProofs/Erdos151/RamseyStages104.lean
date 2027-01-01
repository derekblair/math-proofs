import MathProofs.Erdos151.RamseyCuts104
import MathProofs.Erdos151.RamseyWindow95

/-! A common test for 68-edge deletions at 130 and 131 edges.
Use the full score window to avoid a separate no-high-cut hypothesis.
An unrestricted spoke or support certificate can be used at both budgets. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.CutFloor104
open ActiveCuts.RowMasks ActiveCuts.RowMasks.CutSearch
open Positive97 Positive97.Guard100 Slot

abbrev First := Rank99.Stages V 6 25 67 6 Window94.outer Settled

theorem first (tests : First) : Test67 := by
  intro lo hi X r v d m
  exact Guard100.copy tests r v ⟨d,m⟩

def AtBudget (t : ℕ) (g : List ℕ) : Prop :=
  Settled g ∨ ∀ xs ∈ completions g 7 8 t, ∃ order, spans g xs order = true

abbrev Next (t : ℕ) := Rank99.Stages V 6 25 68 10 Window95.outer (AtBudget t)

theorem next_cut {t : ℕ} (tests : Next t) : Test68 (76+t) := by
  intro X r x cut
  have size := dual_size (G := r.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ x).card = 25 := by omega
  have h := r.thin34.away (mem_univ x)
  obtain ⟨g,pass,f,layout⟩ := Rank99.assemble tests h n cut.2 (Window95.at68 h n cut.2)
  rcases pass with (early|no|yes)|pass
  · exact (not_lt_of_ge cut.1.ge (layout.spoke_bound r.thin34 (mem_univ x) early)).elim
  · apply of_layout r layout cut.1
    intro xs j
    obtain ⟨i,ok⟩ := List.mem_filter.mp j
    exact (no xs i ok).elim
  · exact of_layout r layout cut.1 yes.support
  -- The actual slots give the spanning map as in Window96.of_actual.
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

theorem census_of_stages (floors : CutFloor103.Inputs) (base : First) (more : Next 54) :
    Census34 :=
  census floors (first base) (next_cut more)

theorem six_of_stages (floors : CutFloor103.Inputs) (base : First) (more : Next 54) :
    NoLayer 9 6 30 34 6 117 130 :=
  (census_of_stages floors base more).six

end Erdos151.CutFloor104
