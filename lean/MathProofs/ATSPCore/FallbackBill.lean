import MathProofs.ATSPCore.PricePins
import MathProofs.ATSPCore.Dispatch

/-! Meter the one-path solver at the same output width as the
structured solver. One predecessor choice and one path stack are live. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def fallWeight (n : ℕ) := 4^(n-1)*(1+4*(2*n))^(Nat.clog 2 n)

lemma fall_pos (n : ℕ) : 1 ≤ fallWeight n := by
  unfold fallWeight
  exact Nat.succ_le_of_lt (by positivity)

def closeCap (n b : ℕ) :=
  bothCap (outWidth n b) (money n b+2) (routeCap n b (Nat.clog 2 n))

def fallCap (n b : ℕ) := scanCost n (outWidth n b)+n*closeCap n b+closeCap n b

variable {wgt : V → V → ℤ}

lemma direct_rate (h : ∀ u v, |wgt u v| ≤ 2^b) :
    Bounded (Fallback.direct wgt) (2^b) := by
  refine ⟨by positivity,fun x y => ⟨h x y,fun _ => ?_⟩⟩
  simp [Fallback.direct]

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
variable (c : Kit V I b L) (h : ∀ u v, |wgt u v| ≤ 2^b) (x y : V)

abbrev MatrixBits (V : Type) (b : ℕ) := V → V → Fin (b+2) → Bool

def prices (b : ℕ) (wgt : V → V → ℤ) : MatrixBits V b :=
  fun x y i => decide (digit (wgt x y) i.val)

def directRoads (w : MatrixBits V b) : RoadPort V b → Bool
  | (_,_,.inl false) => true
  | (_,_,.inl true) => false
  | (u,v,.inr i) => w u v i

def closeOne (data : MatrixBits V b) (x y : V) :=
  together c.big (⟨fetch (directRoads data) y x (money N₀ b),money N₀ b+2,money N₀ b+2⟩)
    (route (Fallback.cut x y) c.path (Nat.clog 2 N₀) (directRoads data))

def fallback (data : MatrixBits V b) (x : V) :=
  fold c.big (univ.erase x).toList (fun y => closeOne c data x y)

include h in
theorem fallback_ok :
    FitsRun (fallback c (prices b wgt) x) (Fallback.solve wgt x) (fallWeight N₀) (fallCap N₀ b) := by
  apply scan_bound _ _ _ _ (card_le_univ _) (fall_pos _)
  intro v hv
  have width : b+1 ≤ money N₀ b := by unfold money Chip.width; omega
  have good := safe_larger (x := some (wgt v x)) (Chip.fit_of_bound (h v x)) width
  let d : Roads V Unit b := ⟨Fallback.direct wgt,∅,direct_rate h⟩
  have eq : directRoads (prices b wgt) = roadInput d := by
    funext ⟨u,y,i⟩
    rcases i with (f|i)
    · cases f
      · exact (decide_eq_true (show d.N.direct u y from trivial)).symm
      simp [directRoads,roadInput,d]
    rfl
  rw [closeOne,eq,fetch_value]
  apply plus_ok _ (fall_pos _)
  · exact (literal_ok good).mono (factor (fall_pos _) _) le_rfl
  exact route_ok _ c.path (⟨Fallback.direct wgt,∅,direct_rate h⟩ : Roads V Unit b)
    ((card_le_univ _).trans (Nat.le_pow_clog (by decide) _)) (fall_pos _) (Fallback.visit_one x v (mem_erase.mp hv).1)

end ATSPCore.Meter
