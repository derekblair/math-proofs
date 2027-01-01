import MathProofs.Erdos151.RamseyBridge105

/-! A census through 130 edges using just two deletion floors.
Below 129, choose the slope separately at each edge count. The degree cap
supplies the supporting inequality all the way through degree six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Census106
open CutFloor103
open CutFloor104 (Test67 Test68)

variable {A : SimpleGraph (Fin 34)}

/-- At e = 132 - g, this is the largest integral slope passing the strict
test for a line through the point (8,264). -/
def slope (g : ℕ) := (34*g - 1) / (g + 4)

def intercept (g : ℕ) := 264 - 8*slope g

/-- The seven needs the ceiling of (166 - slope) / 2 in edges. -/
def sevenFloor (g : ℕ) := (167 - slope g) / 2

private theorem prices : ∀ g ≤ 14, 4 ≤ g →
    sevenFloor g ≤ 75 ∧
    (34 - slope g) * (2*(132-g)) < 34 * intercept g ∧
    slope g * 8 + intercept g ≤ 136 + 2*(8*8) ∧
    slope g * 7 + intercept g ≤ 2 * sevenFloor g + 2*(7*7) ∧
    ∀ d ≤ 6, slope g * d + intercept g + 16*d ≤ 2*(132-g) + 2*(d*d) := by
  decide +kernel

/-- At most 128 edges is impossible with these floors. -/
theorem below (h : Thin A univ 8) {e : ℕ} (lo : 118 ≤ e) (hi : e ≤ 128)
    (m : mass A univ = 2*e) (seven : At A 7 (2*sevenFloor (132-e)))
    (eight : At A 8 136) : False := by
  let g := 132 - e
  obtain ⟨_,strict,top,middle,small⟩ := prices g (by unfold g; omega) (by unfold g; omega)
  have eq : 132 - g = e := by unfold g; omega
  rw [eq] at strict small
  have line (x : Fin 34) (i : x ∈ univ) :
      slope g * (neighborsIn A univ x).card + intercept g ≤
        mass A (dual A univ x) + 2*((neighborsIn A univ x).card * (neighborsIn A univ x).card) := by
    have cap := h.deg i
    rcases (show (neighborsIn A univ x).card ≤ 6 ∨ (neighborsIn A univ x).card = 7 ∨
        (neighborsIn A univ x).card = 8 by omega) with d|d|d
    · have bound : rowsum A univ x ≤ (neighborsIn A univ x).card * 8 := by
        have t := sum_le_sum (s := neighborsIn A univ x) fun y _ => h.deg (mem_univ y)
        simpa only [rowsum,sum_const,smul_eq_mul] using t
      have := small _ d
      have split := h.mass_split i
      omega
    · rw [d]
      exact middle.trans (Nat.add_le_add_right (seven x d) _)
    rw [d]
    exact top.trans (Nat.add_le_add_right (eight x d) _)
  have bound := h.line_bound line
  rw [card_univ,Fintype.card_fin,m] at bound
  exact (not_lt_of_ge bound) strict

/-- Floors restricted to residuals without a copy, with a separate
seven price for each size below 129. -/
def BySize : Prop :=
  ∀ {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph 118 130 X), ¬ Contains34 X →
    ∀ e, mass r.graph univ = 2*e →
      At r.graph 7 (if e ≤ 128 then 2 * sevenFloor (132-e) else 152) ∧ At r.graph 8 134

theorem censusBySize (floors : BySize) (first : Test67) (second : Test68 130) : Census34 := by
  intro X minimal
  have r := minimal.1
  by_contra out
  obtain ⟨e,m⟩ := mass_even r.graph univ
  obtain ⟨seven,eight⟩ := floors r out e m
  have count := r.mass_eq.symm.trans m
  by_cases hi : e ≤ 128
  · rw [ite_eq_left hi] at seven
    have low := r.lower
    apply below (e := e) r.thin34 (by omega) hi m seven
    intro x d
    have := eight x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (first r x d (by omega))
  rw [ite_eq_right hi] at seven
  by_cases size : e = 129
  · exact out (Loads105.at129 first r (by omega) seven eight)
  have t : ResidualGraph 130 130 X := ⟨r.loopless,r.edge,by omega,r.upper,r.cap⟩
  exact out (CutFloor104.at130 first second t seven eight)

/-- A uniform version of the starting bounds below 129. -/
def Inputs : Prop :=
  ∀ {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph 118 130 X), ¬ Contains34 X →
    At r.graph 7 (if mass r.graph univ ≤ 256 then 150 else 152) ∧ At r.graph 8 134

theorem census (floors : Inputs) (first : Test67) (second : Test68 130) : Census34 := by
  refine censusBySize ?_ first second
  intro X r out e m
  obtain ⟨seven,eight⟩ := floors r out
  refine ⟨?_,eight⟩
  by_cases hi : e ≤ 128
  · rw [ite_eq_left hi]
    rw [ite_eq_left (show mass r.graph univ ≤ 256 by omega)] at seven
    have low := r.lower
    have count := r.mass_eq.symm.trans m
    have := (prices (132-e) (by omega) (by omega)).1
    intro x d
    exact le_trans (by omega) (seven x d)
  rw [ite_eq_right hi]
  rw [ite_eq_right (show ¬ mass r.graph univ ≤ 256 by omega)] at seven
  exact seven

end Erdos151.Census106
