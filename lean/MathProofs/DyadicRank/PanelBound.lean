import MathProofs.DyadicRank.PanelFeed

/-! Price all determinant trials of one board, with the sieve and scalar CRT.
The rate depends on bit lengths. There is no assumption on the rank of
any modular image. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse

/-- Write the search limit as (l + 2) times a logarithmic factor. -/
def oddFactor (l : ℕ) := 8 * (Nat.clog 2 (l+2) + 1)

def oddSearchRate (l : ℕ) :=
  let N := PrimeTable.limitFor 2 l
  let a := oddFactor l
  2 * PrimeTable.width N * ((Nat.clog 2 N + 2) * a) +
    (a+1) * (PrimeTable.magnitude 2 * (Nat.clog 2 N + 1))

theorem oddSearch_le (l : ℕ) :
    let N := PrimeTable.limitFor 2 l
    PrimeTable.searchColumns N + PrimeTable.screeningColumns 2 N ≤ (l+2)*oddSearchRate l := by
  let N := PrimeTable.limitFor 2 l
  have hn : N = (l+2)*oddFactor l := by
    unfold N PrimeTable.limitFor searchLimit oddFactor
    rw [show Nat.clog 2 2 = 1 by decide]
    ring
  have hp : N+1 ≤ (l+2)*(oddFactor l+1) := by
    rw [hn,Nat.mul_succ]
    omega
  let b := Nat.clog 2 N
  have hs : PrimeTable.searchColumns N =
      (l+2)*(2*PrimeTable.width N*((b+2)*oddFactor l)) := by
    change 2*PrimeTable.width N*((b+2)*N) = _
    conv_lhs => rhs; rhs; rw [hn]
    ring
  change PrimeTable.searchColumns N + (N+1)*(PrimeTable.magnitude 2*(b+1)) ≤ _
  rw [hs]
  exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hp)).trans_eq (by
    dsimp only [oddSearchRate,b,N]
    ring)

/-- The quadratic CRT fits the same scale as the full list of trials.
Use one list factor for the number of trials, the other for the dimension. -/
theorem scalarCRT_le (b k l u t : ℕ) (hl : l+2 ≤ 4*(u+1)*t) :
    tableEntryColumns b l ≤ (l+2) * (92*(u+1)*perCube b k) * t := by
  calc
    _ ≤ (23*l*l+25*l+1)*perCube b k := tableEntryColumns_le b k l
    _ ≤ (23*(l+2)*(l+2))*perCube b k := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ (23*(l+2)*(4*(u+1)*t))*perCube b k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ = _ := by ring

def boardRate (J : Type) [Fintype J] (d : ℕ) :=
  let L := limit J
  let B := L^d
  let b := panelWidth B
  let k := Nat.clog 2 (L+1)
  PanelDet.trialRate b k (Nat.clog 2 d) +
    92*(Nat.clog 2 L+1)*perCube b k + oddSearchRate (Radix.requests B)

theorem boardBudget_le (J : Type) [Fintype J] (d : ℕ) :
    boardBudget J d ≤ (Nat.clog 2 (limit J)*d+4) * boardRate J d * 48^(Nat.clog 2 d / 2) := by
  let L := limit J
  let B := L^d
  let b := panelWidth B
  let k := Nat.clog 2 (L+1)
  let m := Nat.clog 2 d
  let l := Radix.requests B
  let u := Nat.clog 2 L
  let t := 48^(m/2)
  have hl : l ≤ u*d+2 :=
    (moduli_spec 2 B (by decide)).1.symm.trans_le (panel_prime_count L d)
  have ht : 0 < t := by unfold t; positivity
  have hd : d ≤ 4*t := by
    calc
      d ≤ 2^m := Nat.le_pow_clog (by decide) d
      _ ≤ (2^m)^2 := by
        rw [sq]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := PanelDet.side_sq_le m
  have hc := scalarCRT_le b k l u t (by
    linarith only [hl,Nat.mul_le_mul_left u hd,show 1 ≤ t from ht])
  have hs := (oddSearch_le l).trans (Nat.le_mul_of_pos_right _ ht)
  have ha := Nat.mul_le_mul (show l ≤ l+2 by omega) (PanelDet.trialCost_le b k d)
  calc
    _ ≤ (l+2) * boardRate J d * t := by
      refine (Nat.add_le_add (Nat.add_le_add ha hc) hs).trans_eq ?_
      dsimp only [boardRate,l,u,t,m,b,k,B,L]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show l+2 ≤ u*d+4 by omega))

variable {I J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Complete divisor schedule on a positive number of selected rows.
The preceding natural bound also covers the empty determinant. -/
theorem boardDivisor_exponent (R : I → Finset J) (s : Finset I) (hs : 0 < s.card) :
    ((boardDivisor R s).2 : ℝ) ≤
      ((Nat.clog 2 (limit J)*s.card+4 : ℕ) : ℝ) * boardRate J s.card *
        (2*(s.card:ℝ))^(14/5:ℝ) := by
  have h := (boardDivisor_spec R s).2.trans (boardBudget_le J s.card)
  calc
    _ ≤ ((Nat.clog 2 (limit J)*s.card+4 : ℕ) : ℝ) * boardRate J s.card *
        (48:ℝ)^(Nat.clog 2 s.card / 2) := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (PanelDet.scale_exponent s.card hs) (by positivity)

end DyadicRank.Bits
