import Mathproofs.Cubefull.SemanticRoot00
import Mathproofs.Cubefull.SemanticRoot01
import Mathproofs.Cubefull.SemanticRoot02
import Mathproofs.Cubefull.SemanticRoot03
import Mathproofs.Cubefull.SemanticRoot04
import Mathproofs.Cubefull.SemanticRoot05
import Mathproofs.Cubefull.SemanticRoot06
import Mathproofs.Cubefull.SemanticRoot07
import Mathproofs.Cubefull.SemanticRoot08
import Mathproofs.Cubefull.SemanticRoot09
import Mathproofs.Cubefull.SemanticRoot10
import Mathproofs.Cubefull.SemanticRoot11

namespace CubefullSearch.IntBox.Dispatcher

abbrev Vector := Fin 6 → ℚ
def R : ℚ := 247/1000

def left (x : Vector) (i : Fin 3) : ℚ := x ⟨i.val, by omega⟩
def right (x : Vector) (i : Fin 3) : ℚ := x ⟨i.val+3, by omega⟩

def W₀ (x : Vector) : ℚ := 3*x 0+4*x 1+5*x 2
def W₁ (x : Vector) : ℚ := 3*x 3+4*x 4+5*x 5
def M₀ (x : Vector) : ℚ := x 0+x 1+x 2
def M₁ (x : Vector) : ℚ := x 3+x 4+x 5
def m (x : Vector) : ℚ := M₀ x+M₁ x
def A (x : Vector) : ℚ := x 0+x 3
def B (x : Vector) : ℚ := x 1+x 4
def C (x : Vector) : ℚ := x 2+x 5

def pureCost (x : Vector) (i j : Fin 3) : ℚ := m x-left x i-right x j
def progression₀ (x : Vector) (i : Fin 3) : ℚ :=
  m x-W₀ x+((i.val : ℚ)+2)*left x i
def progression₁ (x : Vector) (j : Fin 3) : ℚ :=
  m x-W₁ x+((j.val : ℚ)+2)*right x j

def cost4 : CostSpec := SemanticRoot06.cost4
def cost5 : CostSpec := SemanticRoot06.cost5

/-- The two degree-weighted endpoint budgets, nonnegative log scales,
and failures of the five elementary scans. Interval bounds on the three
pairwise coordinate sums are derived, not assumed. -/
structure Hard (x : Vector) : Prop where
  nonnegative : ∀ j, 0 ≤ x j
  budget₀ : W₀ x ≤ 1
  budget₁ : W₁ x ≤ 1
  fail₀ : R ≤ M₀ x
  fail₁ : R ≤ M₁ x
  fail₂ : R ≤ B x+C x
  rank₄ : R ≤ (m x+2*B x)/3
  rank₅ : R ≤ (m x+2*C x)/3

theorem Hard.box {x : Vector} (h : Hard x) : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  intro j
  refine ⟨h.nonnegative j, ?_⟩
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  simp only [W₀,W₁] at e₀ e₁
  fin_cases j
  · change x 0 ≤ 1
    linarith only [e₀, h.nonnegative 0, h.nonnegative 1, h.nonnegative 2]
  · change x 1 ≤ 1
    linarith only [e₀, h.nonnegative 0, h.nonnegative 1, h.nonnegative 2]
  · change x 2 ≤ 1
    linarith only [e₀, h.nonnegative 0, h.nonnegative 1, h.nonnegative 2]
  · change x 3 ≤ 1
    linarith only [e₁, h.nonnegative 3, h.nonnegative 4, h.nonnegative 5]
  · change x 4 ≤ 1
    linarith only [e₁, h.nonnegative 3, h.nonnegative 4, h.nonnegative 5]
  · change x 5 ≤ 1
    linarith only [e₁, h.nonnegative 3, h.nonnegative 4, h.nonnegative 5]

private theorem root00 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 0)
    (bad : R ≤ pureCost x 0 0) :
    holds IntCover00.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 1
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover00.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root01 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 0)
    (bad₀ : R ≤ progression₀ x 0) (bad₁ : R ≤ progression₁ x 0) :
    holds IntCover01.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 1
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover01.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root02 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 1)
    (bad : R ≤ pureCost x 0 1) :
    holds IntCover02.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover02.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root03 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 1)
    (bad₀ : R ≤ progression₀ x 0) (bad₁ : R ≤ progression₁ x 1) :
    holds IntCover03.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover03.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root04 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad : R ≤ pureCost x 0 2) :
    holds IntCover04.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover04.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root05 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 0)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad₀ : R ≤ progression₀ x 0) (bad₁ : R ≤ progression₁ x 2) :
    holds IntCover05.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 1
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover05.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root06 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 1)
    (hright : ∀ t, right x t ≤ right x 1)
    (bad : R ≤ pureCost x 1 1) :
    holds IntCover06.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover06.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root07 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 1)
    (hright : ∀ t, right x t ≤ right x 1)
    (bad₀ : R ≤ progression₀ x 1) (bad₁ : R ≤ progression₁ x 1) :
    holds IntCover07.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 2
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover07.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root08 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 1)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad : R ≤ pureCost x 1 2) :
    holds IntCover08.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover08.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root09 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 1)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad₀ : R ≤ progression₀ x 1) (bad₁ : R ≤ progression₁ x 2) :
    holds IntCover09.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 2
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover09.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root10 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 2)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad : R ≤ pureCost x 2 2) :
    holds IntCover10.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 1
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad
  intro row hr
  simp only [IntCover10.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

private theorem root11 (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x 2)
    (hright : ∀ t, right x t ≤ right x 2)
    (bad₀ : R ≤ progression₀ x 2) (bad₁ : R ≤ progression₁ x 2) :
    holds IntCover11.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl 0
  have l₁ := hl 1
  have r₀ := hright 0
  have r₁ := hright 1
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ bad₀ bad₁
  intro row hr
  simp only [IntCover11.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,bad₀,bad₁,
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

/-- Exact rational affine front end. Under the two endpoint budgets,
one of the cheap and oriented scans must have exponent below 0.247.
The endpoint order is normalized to avoid duplicating symmetric roots. -/
theorem cannot_all_fail_ordered (x : Vector) (h : Hard x) (i j : Fin 3) (ord : i ≤ j)
    (hl : ∀ t, left x t ≤ left x i)
    (hr : ∀ t, right x t ≤ right x j)
    (modular : R ≤ pureCost x i j ∨
      (R ≤ progression₀ x i ∧ R ≤ progression₁ x j))
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False := by
  fin_cases i <;> fin_cases j
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot00.no_two_failed x h.box (root00 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot01.no_two_failed x h.box (root01 x h hl hr hp₀ hp₁) bad₄ bad₅
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot02.no_two_failed x h.box (root02 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot03.no_two_failed x h.box (root03 x h hl hr hp₀ hp₁) bad₄ bad₅
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot04.no_two_failed x h.box (root04 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot05.no_two_failed x h.box (root05 x h hl hr hp₀ hp₁) bad₄ bad₅
  · norm_num at ord
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot06.no_two_failed x h.box (root06 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot07.no_two_failed x h.box (root07 x h hl hr hp₀ hp₁) bad₄ bad₅
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot08.no_two_failed x h.box (root08 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot09.no_two_failed x h.box (root09 x h hl hr hp₀ hp₁) bad₄ bad₅
  · norm_num at ord
  · norm_num at ord
  · rcases modular with hp | ⟨hp₀,hp₁⟩
    · exact SemanticRoot10.no_two_failed x h.box (root10 x h hl hr hp) bad₄ bad₅
    · exact SemanticRoot11.no_two_failed x h.box (root11 x h hl hr hp₀ hp₁) bad₄ bad₅

end CubefullSearch.IntBox.Dispatcher

#print axioms CubefullSearch.IntBox.Dispatcher.cannot_all_fail_ordered
