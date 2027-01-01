import MathProofs.Erdos151.RamseyPrice98

/-! The degree-four exclusions at order 25 give a second proof path
independent of the order-25 substitution by an 18/30 cut. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Price98
open Weight97

def check4 (g : List ℕ) (ps : Prices) (c b : ℕ) : Bool :=
  included (allRows g) ps && Lane98.check g ps c b &&
    decide (c*15 + allowance 6 ps < 4*b)

def Good4 (g : List ℕ) : Prop := survivors g 6 4 15 false = []

theorem checked4 {g : List ℕ} {ps : Prices} {c b : ℕ} (ok : check4 g ps c b = true) :
    Good4 g := by
  simp only [check4,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Weight97.empty (valid ok.1.1) (Lane98.lower_of_check ok.1.2) ok.2

theorem done4 (h : Batch Good4 family20_45) : Blocked family20_45 6 4 15 :=
  fun g i => ⟨false,h g i⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Price98
