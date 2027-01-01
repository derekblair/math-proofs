import MathProofs.Erdos151.Graph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! The order-63 counting argument on an actual core F.
The local restrictions from the link census are explicit hypotheses. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

def codegree (b v : V) : ℕ :=
  (univ.filter fun x => F.Adj b x ∧ F.Adj v x).card

def marks (b : V) (k : ℕ) : Finset V :=
  (neighborsIn F univ b).filter fun v => codegree F b v = k

def deficit (b : V) : ℤ := ((marks F b 2).card : ℤ) - (marks F b 4).card

/-- Each negative site sends one unit along each of its high edges.
The uniqueness of that edge is used only when summing the row. -/
def received (v : V) : ℤ :=
  ∑ b : V, if deficit F b < 0 ∧ v ∈ marks F b 4 then (1 : ℤ) else 0

theorem mem_marks {b v : V} {k : ℕ} :
    v ∈ marks F b k ↔ F.Adj b v ∧ codegree F b v = k := by
  simp [marks, neighborsIn]

theorem mark_symm {b v : V} {k : ℕ} (h : v ∈ marks F b k) : b ∈ marks F v k := by
  obtain ⟨adj,deg⟩ := (mem_marks F).mp h
  exact (mem_marks F).mpr ⟨adj.symm, by simpa only [codegree, and_comm] using deg⟩

theorem charge_conservation
    (single : ∀ b, deficit F b < 0 → (marks F b 4).card = 1) :
    ∑ v, received F v = ∑ b : V, if deficit F b < 0 then (1 : ℤ) else 0 := by
  unfold received
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases h : deficit F b < 0
  · simp [h, single b h]
  · simp [h]

theorem deficit_eq (b : V)
    (range : ∀ x, F.Adj b x → 2 ≤ codegree F b x ∧ codegree F b x ≤ 4) :
    deficit F b = -∑ x ∈ neighborsIn F univ b, ((codegree F b x : ℤ) - 3) := by
  have count (k : ℕ) : ((marks F b k).card : ℤ) =
      ∑ x ∈ neighborsIn F univ b, if codegree F b x = k then (1 : ℤ) else 0 := by
    simp [marks, ← sum_filter]
  unfold deficit
  rw [count, count, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  have hr := range x (mem_filter.mp hx).2
  split_ifs <;> omega

/-- The global codegree inequality is the directed-incidence form of T(F) ≥ e(F).
The source and capacity bounds come from the link and overlap tests. -/
theorem links_balanced
    (range : ∀ b x, F.Adj b x → 2 ≤ codegree F b x ∧ codegree F b x ≤ 4)
    (mean : 0 ≤ ∑ b, ∑ x ∈ neighborsIn F univ b, ((codegree F b x : ℤ) - 3))
    (single : ∀ b, deficit F b < 0 → (marks F b 4).card = 1)
    (capacity : ∀ v, 0 < received F v → received F v < deficit F v) :
    ∀ v, deficit F v = 0 := by
  have net : ∑ b, deficit F b ≤ 0 := by
    simp_rw [fun b => deficit_eq F b (range b), sum_neg_distrib]
    exact neg_nonpos.mpr mean
  let give (v : V) : ℤ := if deficit F v < 0 then 1 else 0
  let gap (v : V) := deficit F v + give v - received F v
  have hn (v : V) : 0 ≤ received F v := by
    apply sum_nonneg
    intro b _
    split <;> decide
  have localGap (v : V) : 0 ≤ gap v ∧ (gap v = 0 → received F v = 0) := by
    have hn' := hn v
    have hc := capacity v
    dsimp [gap,give]
    split
    · rename_i h
      have hd : deficit F v = -1 := by
        have hm := single v h
        unfold deficit at *
        omega
      omega
    · omega
  have total : ∑ v, gap v ≤ 0 := by
    dsimp [gap]
    rw [sum_sub_distrib, sum_add_distrib, charge_conservation F single]
    change (∑ v, deficit F v) + (∑ v, give v) - (∑ v, give v) ≤ 0
    simpa using net
  have zero (v : V) : gap v = 0 :=
    le_antisymm ((single_le_sum (f := gap) (fun w _ => (localGap w).1)
      (mem_univ v)).trans total) (localGap v).1
  have none (v : V) : received F v = 0 := (localGap v).2 (zero v)
  have noSource : ∑ v, give v = 0 := by
    change (∑ b : V, if deficit F b < 0 then (1 : ℤ) else 0) = 0
    rw [← charge_conservation F single]
    exact sum_eq_zero fun v _ => none v
  intro v
  have h := single_le_sum (f := give)
    (fun w _ => show 0 ≤ give w by unfold give; split <;> decide) (mem_univ v)
  rw [noSource] at h
  have g := zero v
  dsimp [gap] at g
  have nonneg : 0 ≤ give v := by unfold give; split <;> decide
  have nr := none v
  omega

/-- Two conclusions of the common-four matching classification at balance.
A surviving high edge has a shared low neighbor, but no incident high edge
allows two adjacent lows in the same link. -/
def PairingRule : Prop :=
  ∀ b v, v ∈ marks F b 4 →
    (∃ x, x ∈ marks F b 2 ∧ x ∈ marks F v 2) ∧
    (∀ x ∈ marks F b 2, ∀ y ∈ marks F b 2, ¬ F.Adj x y)

theorem no_balanced_high (balanced : ∀ v, deficit F v = 0)
    (pairing : PairingRule F) (b v : V) (h : v ∈ marks F b 4) : False := by
  obtain ⟨x,hb,hv⟩ := (pairing b v h).1
  have lb := mark_symm F hb
  have lv := mark_symm F hv
  have pos : 0 < (marks F x 2).card := card_pos.mpr ⟨b, lb⟩
  have eq := balanced x
  unfold deficit at eq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (marks F x 4).card by omega)
  exact (pairing x w hw).2 b lb v lv ((mem_marks F).mp h).1

end Erdos151
