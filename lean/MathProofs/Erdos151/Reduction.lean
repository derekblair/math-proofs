import MathProofs.Erdos151.Colors
import MathProofs.Erdos151.Mixed

/-!
The conditional reduction for the K₄-free H = 13 band.
`Inputs` lists the remaining obligations. No instance of it is assumed globally.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] (G F : SimpleGraph V)

/-- Selecting an edge-minimal noncolorable subgraph on the same vertices
allows isolated vertices outside the support. -/
def Core : Prop := F ≤ G ∧ Minimal (fun Q : SimpleGraph V => ¬ ColorableOn Q univ) F

theorem select_core (bad : ¬ ColorableOn G univ) : ∃ F, Core G F :=
  exists_minimal_le_of_wellFoundedLT (fun Q : SimpleGraph V => ¬ ColorableOn Q univ) G bad

def Bounded : Prop := ∀ b, (neighborsIn G univ b).card ≤ 12

def ActiveIn (R : Finset V) : Prop := ∃ x ∈ R, ∃ y, F.Adj x y

def Centered (R : Finset V) : Prop :=
  ∃ b : V, b ∉ R ∧ ∀ x : V, x ∉ R → x ≠ b → G.Adj b x

def FreeIn (R : Finset V) (k : ℕ) : Prop := ∃ S ⊆ R, k ≤ S.card ∧ Free G S

/-- Residual sizes and retained-vertex conditions in the written argument.
The constructors specify local data only, without a free-set conclusion. -/
inductive Route (G F : SimpleGraph V) (R : Finset V) : ℕ → Prop where
  | active57 (size : R.card = 57) (active : ActiveIn F R) : Route G F R 12
  | cut56 (size : R.card = 56) (small : Fintype.card V ≤ 64)
      (center : Centered G R) : Route G F R 12
  | active49 (size : R.card = 49) (active : ActiveIn F R) : Route G F R 11
  | protected48 (size : R.card = 48) (x : V) (mem : x ∈ R)
      (deg : (neighborsIn G R x).card ≤ 9) (lone : (R.filter (Lone G x)).card ≤ 4) :
      Route G F R 11
  | star41 (size : R.card = 41) : Route G F R 10
  | active35 (size : R.card = 35) (active : ActiveIn F R) : Route G F R 9
  | protected34 (size : R.card = 34) (x : V) (mem : x ∈ R)
      (cap : (neighborsIn G R x).card + (R.filter (Lone G x)).card ≤ 11) :
      Route G F R 9

def Plan : Prop :=
  ∃ (A R : Finset V) (k : ℕ), Legal G A R ∧ A.card + k = 13 ∧ Route G F R k

/-- The unsupplied residual theorems. The two colorable protected cases
require just the stated Ramsey inputs, not a free-set hypothesis. -/
structure Transfers : Prop where
  active57 : ∀ R : Finset V, R.card = 57 → ActiveIn F R → FreeIn G R 12
  cut56 : ∀ R : Finset V, R.card = 56 → Fintype.card V ≤ 64 → Centered G R → FreeIn G R 12
  active49 : ∀ R : Finset V, R.card = 49 → ActiveIn F R → FreeIn G R 11
  ramsey41 : ∀ R : Finset V, R.card = 48 → RamseyOn R 41 10
  uncolored48 : ∀ R : Finset V, R.card = 48 → ¬ ColorableOn G R → FreeIn G R 11
  star41 : ∀ R : Finset V, R.card = 41 → FreeIn G R 10
  active35 : ∀ R : Finset V, R.card = 35 → ActiveIn F R → FreeIn G R 9
  ramsey28 : ∀ R : Finset V, R.card = 34 → RamseyOn R 28 8
  uncolored34 : ∀ R : Finset V, R.card = 34 → ¬ ColorableOn G R → FreeIn G R 9

theorem route_free (t : Transfers G F) {R : Finset V} {k : ℕ} (r : Route G F R k) :
    FreeIn G R k := by
  cases r with
  | active57 sz act => exact t.active57 R sz act
  | cut56 sz small center => exact t.cut56 R sz small center
  | active49 sz act => exact t.active49 R sz act
  | protected48 sz x hx deg lone =>
    by_cases c : ColorableOn G R
    · obtain ⟨S,hs,size,hf⟩ := residual48 sz (t.ramsey41 R sz) c hx deg lone
      exact ⟨S,hs,size.ge,hf⟩
    · exact t.uncolored48 R sz c
  | star41 sz => exact t.star41 R sz
  | active35 sz act => exact t.active35 R sz act
  | protected34 sz x hx cap =>
    by_cases c : ColorableOn G R
    · obtain ⟨S,hs,size,hf⟩ := residual34 sz (t.ramsey28 R sz) c hx cap
      exact ⟨S,hs,size.ge,hf⟩
    · exact t.uncolored34 R sz c

theorem plan_free (t : Transfers G F) (p : Plan G F) : HasFree G 13 := by
  obtain ⟨A,R,k,legal,size,route⟩ := p
  obtain ⟨S,hs,card,hf⟩ := route_free G F t route
  obtain ⟨free,total⟩ := glue G legal hs hf
  exact ⟨A ∪ S, by omega, free⟩

/-- What still has to be derived for a plan-free order-63 core. -/
structure MixedCase : Prop where
  high : ∃ b v, v ∈ marks F b 4
  range : ∀ b x, F.Adj b x → 2 ≤ codegree F b x ∧ codegree F b x ≤ 4
  mean : 0 ≤ ∑ b, ∑ x ∈ neighborsIn F univ b, ((codegree F b x : ℤ) - 3)
  single : ∀ b, deficit F b < 0 → (marks F b 4).card = 1
  capacity : ∀ v, 0 < received F v → received F v < deficit F v
  coupling : (∀ v, deficit F v = 0) → PairingRule F

theorem mixed_impossible (m : MixedCase F) : False := by
  obtain ⟨b,v,h⟩ := m.high
  have bal := links_balanced F m.range m.mean m.single m.capacity
  exact no_balanced_high F bal (m.coupling bal) b v h

/-- Explicit missing constructions for the three ranges of orders. -/
structure Inputs : Prop where
  transfers : Transfers G F
  at63 : Fintype.card V = 63 → ¬ Plan G F → MixedCase F
  at64 : Fintype.card V = 64 → Plan G F
  later : 65 ≤ Fintype.card V → Plan G F

theorem free_of_inputs (n : 63 ≤ Fintype.card V) (i : Inputs G F) : HasFree G 13 := by
  apply plan_free G F i.transfers
  by_cases h : Fintype.card V = 63
  · exact Classical.byContradiction fun np => mixed_impossible F (i.at63 h np)
  by_cases h' : Fintype.card V = 64
  · exact i.at64 h'
  exact i.later (by omega)

/-- The high-degree and colorable cases are discharged without any core inputs.
Only the lower half of H = 13 is used. -/
theorem free_thirteen (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (ramsey : Forces V 13) (supply : Bounded G → ∀ F, Core G F → Inputs G F) :
    HasFree G 13 := by
  by_cases bounded : Bounded G
  · by_cases c : ColorableOn G univ
    · exact colorable_case ramsey c
    obtain ⟨Q,hQ⟩ := select_core G c
    exact free_of_inputs G Q n (supply bounded Q hQ)
  · unfold Bounded at bounded
    obtain ⟨b,hb⟩ := not_forall.mp bounded
    exact ⟨neighborsIn G univ b, by omega, neighborhood_free G hk univ b⟩

/-- Conditional form of PR #179. The final premise is not yet proved. -/
theorem conditional_bound (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : H13 V) (supply : Bounded G → ∀ F, Core G F → Inputs G F) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_bound G (free_thirteen G hk n h.1 supply)

end Erdos151
