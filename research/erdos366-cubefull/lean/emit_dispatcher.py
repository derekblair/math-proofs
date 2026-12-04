#!/usr/bin/env python3
"""Emit the head theorem connecting integer box roots to named budgets."""
from itertools import product

HEADER='''import Mathproofs.Cubefull.SemanticRoot00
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

'''

def prelim(i,j,s,k):
    name=f'{k:02d}'
    ic='IntCover'+name
    props=(f'    (bad : R ≤ pureCost x {i} {j})' if s==0 else
           f'    (bad₀ : R ≤ progression₀ x {i}) (bad₁ : R ≤ progression₁ x {j})')
    bad='bad' if s==0 else 'bad₀ bad₁'
    evbad='bad' if s==0 else 'bad₀,bad₁'
    max_l=[t for t in range(3) if t!=i]
    max_r=[t for t in range(3) if t!=j]
    # Two budgets and five failures; four dominance rows; one or two
    # modular failure rows; and two bounds for each of three paired sums.
    rows=17+(1 if s==0 else 2)
    chain=' | '.join(['hr']*rows)
    return f'''private theorem root{name} (x : Vector) (h : Hard x)
    (hl : ∀ t, left x t ≤ left x {i})
    (hright : ∀ t, right x t ≤ right x {j})
{props} :
    holds {ic}.rootRows x := by
  have e₀ := h.budget₀
  have e₁ := h.budget₁
  have f₀ := h.fail₀
  have f₁ := h.fail₁
  have f₂ := h.fail₂
  have f₃ := h.rank₄
  have f₄ := h.rank₅
  have l₀ := hl {max_l[0]}
  have l₁ := hl {max_l[1]}
  have r₀ := hright {max_r[0]}
  have r₁ := hright {max_r[1]}
  norm_num [R,W₀,W₁,M₀,M₁,m,A,B,C,left,right,pureCost,progression₀,progression₁]
    at e₀ e₁ f₀ f₁ f₂ f₃ f₄ l₀ l₁ r₀ r₁ {bad}
  intro row hr
  simp only [{ic}.rootRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with {chain}
  all_goals subst row
  all_goals norm_num [Row.eval]
  all_goals linarith only [e₀,e₁,f₀,f₁,f₂,f₃,f₄,l₀,l₁,r₀,r₁,{evbad},
    h.nonnegative 0,h.nonnegative 1,h.nonnegative 2,
    h.nonnegative 3,h.nonnegative 4,h.nonnegative 5]

'''

ASSEMBLE='''/-- Exact rational affine front end. Under the two endpoint budgets,
one of the cheap and oriented scans must have exponent below 0.247.
The endpoint order is normalized to avoid duplicating symmetric roots. -/
theorem cannot_all_fail_ordered (x : Vector) (h : Hard x) (i j : Fin 3) (ord : i ≤ j)
    (hl : ∀ t, left x t ≤ left x i)
    (hr : ∀ t, right x t ≤ right x j)
    (modular : R ≤ pureCost x i j ∨
      (R ≤ progression₀ x i ∧ R ≤ progression₁ x j))
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False := by
  fin_cases i <;> fin_cases j
'''

if __name__=='__main__':
    print(HEADER,end='')
    k=0
    for i,j in product(range(3),repeat=2):
        if i>j:continue
        for s in range(2):
            print(prelim(i,j,s,k),end='')
            k+=1
    print(ASSEMBLE,end='')
    k=0
    for i,j in product(range(3),repeat=2):
        if i>j:
            print('  · norm_num at ord')
        else:
            print('  · rcases modular with hp | ⟨hp₀,hp₁⟩')
            print(f'    · exact SemanticRoot{k:02d}.no_two_failed x h.box (root{k:02d} x h hl hr hp) bad₄ bad₅')
            k+=1
            print(f'    · exact SemanticRoot{k:02d}.no_two_failed x h.box (root{k:02d} x h hl hr hp₀ hp₁) bad₄ bad₅')
            k+=1
    print('''
end CubefullSearch.IntBox.Dispatcher

#print axioms CubefullSearch.IntBox.Dispatcher.cannot_all_fail_ordered''')
