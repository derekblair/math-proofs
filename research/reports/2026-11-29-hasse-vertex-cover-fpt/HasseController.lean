import HasseOrderTerm
import HasseBitAddress

set_option maxRecDepth 8000

/-! One controller for the order stage and the readout, with a uniform bound.
The controller is the order stage of `HasseOrderLoop` between a preparation and
a cleanup supplied by a consumer, followed by the readout of the accumulator
onto the output port. Its cost is bounded by a primitive-recursive factor in the
cover bound times a polynomial in the input length, given a bound of that shape
on the consumer. A consumer whose round adds the term of the core order as a
natural number therefore yields `Stack.Computes` and the headline. The term of a
core order is a natural number: it is the number of boards of the order. -/
namespace HasseCounting.Stack.Ctrl

open Lean Elab Tactic Meta

/-- Visit each complete application before its arguments in left-to-right
order. Traversing the function spine with `visit = false` skips partial
applications and the head, just as folding over `getAppArgs` does. -/
private def collectMonos (e : Expr) (acc : Array Expr) (visit : Bool) : Array Expr :=
  match e with
  | .app f x =>
    let acc :=
      if visit && (e.getAppFn.isConstOf ``HMul.hMul || e.getAppFn.isConstOf ``HPow.hPow)
      then acc.push e else acc
    collectMonos x (collectMonos f acc false) true
  | .fvar _ => if visit then acc.push e else acc
  | _ => acc

/-- Prove `a ≤ b` between polynomial expressions in naturals. Both sides are
normalized with `ring_nf`, and `linarith` is given the nonnegativity of every
variable, product and power of type `ℕ` in the goal. -/
elab "poly_le" : tactic => withMainContext do
  evalTactic (← `(tactic| ring_nf))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut g := g
  for e in collectMonos t #[] true do
    if ← isDefEq (← inferType e) (mkConst ``Nat) then
      let p ← mkAppM ``Nat.zero_le #[e]
      let (_, g') ← (← g.assert `mono (← inferType p) p).intro1P
      g := g'
  replaceMainGoal [g]
  evalTactic (← `(tactic| linarith))

open HasseVertexCoverFPT Odometer Arith Routines Loop

/-! ### The costs of the order stage -/

section Bounds
open Cover Census

variable {K : Type} [DecidableEq K]

theorem interCost_le (n : ℕ) : interCost n ≤ 64 * (n+1)^3 := by
  unfold interCost; poly_le

theorem readCost_le (n S : ℕ) : readCost n S ≤ 32 * (n+1) * (S+1) := by
  unfold readCost; poly_le

theorem pairCost_le (n S : ℕ) : pairCost n S ≤ 64 * (n+1)^3 * (S+1) := by
  unfold pairCost interCost markCost readCost bumpCost; poly_le

/-- The greedy cover costs at most `2^16 (n+1)^5` transitions. -/
theorem coverCost_le (n : ℕ) : coverCost n ≤ 2^16 * (n+1)^5 := by
  unfold coverCost scanCost listCost rowCost
  unfold Cover.initCost pairCost
  unfold markCost interCost readCost bumpCost
  poly_le

theorem setupCost_le (S h : ℕ) : setupCost S h ≤ 64 * (h+1)^2 * (S+1) := by
  unfold setupCost; poly_le

/-- The census is monotone in the sum of the label numbers. -/
theorem censusCost_mono (h S S' n T : ℕ) (hS : S ≤ S') :
    censusCost h S n T ≤ censusCost h S' n T := by
  unfold censusCost labelCost Census.stepCost
  gcongr

/-- The sweep is monotone in the sum of the label numbers and in the cost of its body. -/
theorem sweepCost_mono (h S S' n cp cp' : ℕ) (hS : S ≤ S') (hcp : cp ≤ cp') :
    sweepCost h S n cp ≤ sweepCost h S' n cp' := by
  unfold sweepCost
  gcongr

/-- The census costs at most `2^12 (h+1)^2 (S+1) (n+1)^3 (T+1)` transitions. -/
theorem censusCost_le (h S n T : ℕ) :
    censusCost h S n T ≤ 2^12 * (h+1)^2 * (S+1) * (n+1)^3 * (T+1) := by
  unfold censusCost labelCost Census.stepCost Census.initCost
  poly_le

theorem one_le_pow_self (h : ℕ) : 1 ≤ h^h := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact Nat.one_le_pow _ _ (by omega)

/-- The sweep of a core of length `h` costs at most `h^h` times a polynomial in
the label sum, the number of labels and the cost `cp` of its body. -/
theorem sweepCost_le (h n cp : ℕ) :
    sweepCost h (n*h) n cp ≤ h^h * (2^14 * ((h+1)^6 * (n+1)^3 + cp)) := by
  have hp := one_le_pow_self h
  have e1 : (h*(5*h+12+h*(10*h+(2*(2*(h*(2*(n*h)+3+1)+h+2)+(2*(n*h)+3)) + (5*n*n+3*n+4) + 1)+19))+1+ (h*(2*h+4)+1)+(cp+2+2*h*h)) +h*(2*h+6)+5 ≤ 2^13 * ((h+1)^6 * (n+1)^3 + cp) := by
    poly_le
  unfold sweepCost
  calc h^h*((h*(5*h+12+h*(10*h+(2*(2*(h*(2*(n*h)+3+1)+h+2)+(2*(n*h)+3)) + (5*n*n+3*n+4) + 1)+19))+1+ (h*(2*h+4)+1)+(cp+2+2*h*h))+h*(2*h+6)+5)+1
      ≤ h^h * (2^13 * ((h+1)^6 * (n+1)^3 + cp)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (h^h) e1) 1
    _ ≤ h^h * (2^14 * ((h+1)^6 * (n+1)^3 + cp)) := by poly_le

/-- Products of three and four factors are monotone. -/
theorem mul3_le {a b c a' b' c' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') :
    a * b * c ≤ a' * b' * c' := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

theorem mul4_le {a b c d a' b' c' d' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' := Nat.mul_le_mul (mul3_le h1 h2 h3) h4

theorem mul5_le {a b c d e a' b' c' d' e' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
    (h4 : d ≤ d') (h5 : e ≤ e') : a * b * c * d * e ≤ a' * b' * c' * d' * e' :=
  Nat.mul_le_mul (mul4_le h1 h2 h3 h4) h5

/-- Powers of a natural number grow with the exponent. -/
theorem pow2_le (a : ℕ) : a ≤ a^2 := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) a

theorem pow4_le (a : ℕ) : a ≤ a^4 := Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) a

theorem pow5_le (a : ℕ) : a ≤ a^5 := Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) a

theorem pow_mono (i j : ℕ) (hi : 0 < i) (h : i ≤ j) (a : ℕ) : a^i ≤ a^j := by
  cases a with
  | zero => simp [Nat.zero_pow hi]
  | succ a => exact Nat.pow_le_pow_right (Nat.succ_pos a) h

/-- The number of types of a core order of length `h`. -/
theorem types_le (h : ℕ) : types h + 1 ≤ 3 * (h+1)^2 := by
  unfold types; poly_le

/-- The label numbers of the core sum to at most `n` per entry. -/
theorem ids_sum {I : Input} (cs : List (Vertex I)) :
    (ids cs).sum ≤ I.n * cs.length := by
  unfold ids
  induction cs with
  | nil => simp
  | cons v cs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have hv := v.id.isLt
    calc v.id.val + (List.map (fun v => ↑v.id) cs).sum ≤ I.n * cs.length + I.n := by omega
      _ = I.n * (cs.length + 1) := by ring

/-- The round body costs at most `2^15 (2*k+1)^6 (n+1)^4 + cp` transitions when
the core has at most `2k` entries. -/
theorem bodyCost_le (I : Input) {k cp : ℕ}
    (hh : (Exec.core I).length ≤ 2*k) :
    bodyCost I cp ≤ 2^15 * (2*k+1)^6 * (I.n+1)^4 + cp := by
  have hS : (ids (Exec.core I)).sum ≤ I.n * (Exec.core I).length := ids_sum _
  have hT := types_le (Exec.core I).length
  have hK1 : (Exec.core I).length+1 ≤ 2*k+1 := by omega
  have hS1 : I.n * (Exec.core I).length + 1 ≤ (I.n+1) * (2*k+1) := by
    calc I.n * (Exec.core I).length + 1
        ≤ I.n * (Exec.core I).length + I.n + ((Exec.core I).length+1) := by omega
      _ = (I.n+1) * ((Exec.core I).length+1) := by ring
      _ ≤ (I.n+1) * (2*k+1) := Nat.mul_le_mul_left (I.n+1) hK1
  have hT' : types (Exec.core I).length + 1 ≤ 3 * (2*k+1)^2 :=
    hT.trans (Nat.mul_le_mul_left (3) (Nat.pow_le_pow_left hK1 2))
  have c0 : censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n (types (Exec.core I).length) ≤
      censusCost (Exec.core I).length (I.n * (Exec.core I).length) I.n (types (Exec.core I).length) :=
    censusCost_mono _ _ _ _ _ hS
  have c1 : censusCost (Exec.core I).length (I.n * (Exec.core I).length) I.n
      (types (Exec.core I).length) ≤
      2^12 * ((Exec.core I).length+1)^2 * (I.n * (Exec.core I).length+1) * (I.n+1)^3 *
        (types (Exec.core I).length+1) := censusCost_le _ _ _ _
  have c2 : 2^12 * ((Exec.core I).length+1)^2 * (I.n * (Exec.core I).length+1) * (I.n+1)^3 *
        (types (Exec.core I).length+1) ≤
      2^12 * (2*k+1)^2 * ((I.n+1) * (2*k+1)) * (I.n+1)^3 * (3 * (2*k+1)^2) :=
    mul5_le le_rfl (Nat.pow_le_pow_left hK1 2) hS1 le_rfl hT'
  have c3 : censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n (types (Exec.core I).length) ≤
      2^12 * (2*k+1)^2 * ((I.n+1) * (2*k+1)) * (I.n+1)^3 * (3 * (2*k+1)^2) :=
    (c0.trans c1).trans c2
  have c4 : 2^12 * (2*k+1)^2 * ((I.n+1) * (2*k+1)) * (I.n+1)^3 * (3 * (2*k+1)^2) =
      (3 * 2^12) * (2*k+1)^5 * (I.n+1)^4 := by ring
  have c5 : (3 * 2^12) * (2*k+1)^5 * (I.n+1)^4 ≤ 2^14 * (2*k+1)^6 * (I.n+1)^4 :=
    mul3_le (show (3:ℕ) * 2^12 ≤ 2^14 by norm_num) (pow_mono 5 6 (by decide) (by decide) _) le_rfl
  have c8 : censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n (types (Exec.core I).length) ≤
      2^14 * (2*k+1)^6 * (I.n+1)^4 := (c3.trans (le_of_eq c4)).trans c5
  have c6 : I.n + types (Exec.core I).length + 1 ≤ 4 * ((2*k+1)^2 * (I.n+1)) := by
    have h1 : (I.n+1) ≤ (2*k+1)^2 * (I.n+1) :=
      Nat.le_mul_of_pos_left (I.n+1) (Nat.pow_pos (Nat.succ_pos (2*k)))
    have h2 : 3 * (2*k+1)^2 ≤ 3 * ((2*k+1)^2 * (I.n+1)) :=
      Nat.mul_le_mul_left (3) (Nat.le_mul_of_pos_right ((2*k+1)^2) (show 0 < I.n+1 by omega))
    calc I.n + types (Exec.core I).length + 1 ≤ (I.n+1) + 3*((Exec.core I).length+1)^2 := by omega
      _ ≤ (I.n+1) + 3*((2*k+1)^2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (3) (Nat.pow_le_pow_left hK1 2)) _
      _ ≤ (2*k+1)^2 * (I.n+1) + 3*((2*k+1)^2 * (I.n+1)) := Nat.add_le_add h1 h2
      _ = 4 * ((2*k+1)^2 * (I.n+1)) := by ring
  have c7 : 4 * ((2*k+1)^2 * (I.n+1)) ≤ 2^14 * ((2*k+1)^6 * (I.n+1)^4) :=
    Nat.mul_le_mul (show (4:ℕ) ≤ 2^14 by norm_num) (Nat.mul_le_mul (pow_mono 2 6 (by decide) (by decide) _) (pow4_le _))
  have c9 : I.n + types (Exec.core I).length + 1 ≤ 2^14 * (2*k+1)^6 * (I.n+1)^4 :=
    ((c6.trans c7).trans (le_of_eq (by ring : 2^14 * ((2*k+1)^6 * (I.n+1)^4) =
      2^14 * (2*k+1)^6 * (I.n+1)^4)))
  unfold bodyCost
  calc censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n (types (Exec.core I).length) +
      (cp + (I.n + types (Exec.core I).length + 1))
      ≤ 2^14 * (2*k+1)^6 * (I.n+1)^4 + (cp + 2^14 * (2*k+1)^6 * (I.n+1)^4) :=
        Nat.add_le_add c8 (Nat.add_le_add_left c9 cp)
    _ = 2^15 * (2*k+1)^6 * (I.n+1)^4 + cp := by ring

theorem pow_self_le (h k : ℕ) (hh : h ≤ 2*k) : h^h ≤ (2*k)^(2*k) := by
  cases h with
  | zero =>
    show (1:ℕ) ≤ (2*k)^(2*k)
    exact Nat.zero_lt_one.trans_le (one_le_pow_self (2*k))
  | succ h =>
    exact (Nat.pow_le_pow_left hh _).trans (Nat.pow_le_pow_right (show 0 < 2*k by omega) hh)

/-- Multiplication by `(2k)^(2k)` does not decrease. -/
theorem le_mul_pow2k (k x : ℕ) : x ≤ (2*k)^(2*k) * x :=
  Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (one_le_pow_self (2*k)))

/-- A factor of the uniform bound on the order stage. -/
def ordFactor (k c : ℕ) : ℕ := ((2*k)^(2*k) + 1) * (2^31 * ((2*k+1)^6 + c))

/-- The order stage with a body of cost at most `cp` costs at most
`((2k)^(2k)+1) (2^31 ((2k+1)^6 (n+1)^5 + cp))` transitions when the core has
at most `2k` entries. -/
theorem ordersCost_le (I : Input) {k cp : ℕ} (h : hasCoverAtMost I k) :
    ordersCost I cp ≤ ((2*k)^(2*k) + 1) * (2^31 * ((2*k+1)^6 * (I.n+1)^5 + cp)) := by
  have hl : (Exec.core I).length = (chosen I).card := by
    rw [(Exec.core_perm I).length_eq,Finset.length_toList]
  have hh : (Exec.core I).length ≤ 2*k := hl ▸ chosen_le h
  have hS : (ids (Exec.core I)).sum ≤ I.n * (Exec.core I).length := ids_sum _
  have hpow : (Exec.core I).length^(Exec.core I).length ≤ (2*k)^(2*k) := pow_self_le _ _ hh
  have hK1 : (Exec.core I).length+1 ≤ 2*k+1 := by omega
  have hK4 : (I.n+1)^5 ≤ (2*k+1)^6 * (I.n+1)^5 :=
    Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (Nat.one_le_pow 6 (2*k+1) (show 0 < 2*k+1 by omega)))
  have hK6' : (2*k+1)^2 ≤ (2*k+1)^6 * (I.n+1)^5 :=
    (pow_mono 2 6 (by decide) (by decide) (2*k+1)).trans
      (Nat.le_mul_of_pos_right ((2*k+1)^6) (Nat.pow_pos (Nat.succ_pos I.n)))
  have hK7 : (ids (Exec.core I)).sum + 1 ≤ (I.n+1) * (2*k+1) := by
    calc (ids (Exec.core I)).sum + 1 ≤ I.n * (Exec.core I).length + 1 := by omega
      _ ≤ I.n * (Exec.core I).length + I.n + ((Exec.core I).length+1) := by omega
      _ = (I.n+1) * ((Exec.core I).length+1) := by ring
      _ ≤ (I.n+1) * (2*k+1) := Nat.mul_le_mul_left (I.n+1) hK1
  have hK8 : (ids (Exec.core I)).sum ≤ (I.n+1) * (2*k+1) := by
    calc (ids (Exec.core I)).sum ≤ I.n * (Exec.core I).length := hS
      _ ≤ I.n * (2*k) := Nat.mul_le_mul_left (I.n) hh
      _ ≤ I.n * (2*k) + I.n + (2*k+1) := by omega
      _ = (I.n+1) * (2*k+1) := by ring
  -- the cover
  have a1 : Cover.coverCost I.n ≤ (2*k)^(2*k) * (2^16 * ((2*k+1)^6 * (I.n+1)^5)) :=
    ((coverCost_le _).trans (le_mul_pow2k k (2^16 * (I.n+1)^5))).trans
      (Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl hK4))
  -- the setup
  have a2 : setupCost (ids (Exec.core I)).sum (Exec.core I).length ≤
      (2*k)^(2*k) * (2^7 * ((2*k+1)^6 * (I.n+1)^5)) := by
    have h2 : (64 * ((Exec.core I).length+1)^2) * ((ids (Exec.core I)).sum+1) ≤
        (64 * (2*k+1)^2) * ((I.n+1) * (2*k+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hK1 2)) hK7
    have h3 : (64 * (2*k+1)^2) * ((I.n+1) * (2*k+1)) = 2^6 * ((2*k+1)^3 * (I.n+1)) := by ring
    have h4 : 2^6 * ((2*k+1)^3 * (I.n+1)) ≤ 2^7 * ((2*k+1)^6 * (I.n+1)^5) :=
      Nat.mul_le_mul (show (2:ℕ)^6 ≤ 2^7 by norm_num) (Nat.mul_le_mul (pow_mono 3 6 (by decide) (by decide) _) (pow5_le _))
    have h5 : 2^7 * ((2*k+1)^6 * (I.n+1)^5) ≤ (2*k)^(2*k) * (2^7 * ((2*k+1)^6 * (I.n+1)^5)) :=
      le_mul_pow2k k _
    have h0 : setupCost (ids (Exec.core I)).sum (Exec.core I).length ≤
        (64 * ((Exec.core I).length+1)^2) * ((ids (Exec.core I)).sum+1) := setupCost_le _ _
    exact (((h0.trans h2).trans (le_of_eq h3)).trans h4).trans h5
  -- the sweep
  have a3 : sweepCost (Exec.core I).length (ids (Exec.core I)).sum I.n (bodyCost I cp) ≤
      (2*k)^(2*k) * (2^30 * ((2*k+1)^6 * (I.n+1)^5) + 2^14 * cp) := by
    have b := bodyCost_le I (k := k) (cp := cp) hh
    have b'' : (2^15 * (2*k+1)^6) * (I.n+1)^4 ≤ (2^15 * (2*k+1)^6) * (I.n+1)^5 :=
      Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (show 0 < I.n+1 by omega) (by decide))
    have b' : (2^15 * (2*k+1)^6) * (I.n+1)^4 ≤ 2^15 * ((2*k+1)^6 * (I.n+1)^5) :=
      b''.trans (le_of_eq (show (2^15 * (2*k+1)^6) * (I.n+1)^5 =
        2^15 * ((2*k+1)^6 * (I.n+1)^5) by ring))
    have h3 : ((Exec.core I).length+1)^6 * (I.n+1)^3 ≤ (2*k+1)^6 * (I.n+1)^5 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hK1 6) (Nat.pow_le_pow_right (show 0 < I.n+1 by omega) (show (3:ℕ) ≤ 5 by decide))
    have s1 : ((Exec.core I).length+1)^6 * (I.n+1)^3 + bodyCost I cp ≤
        (2*k+1)^6 * (I.n+1)^5 + (2^15 * ((2*k+1)^6 * (I.n+1)^5) + cp) :=
      Nat.add_le_add h3 (b.trans (Nat.add_le_add_right b' cp))
    have m : sweepCost (Exec.core I).length (ids (Exec.core I)).sum I.n (bodyCost I cp) ≤
        sweepCost (Exec.core I).length (I.n * (Exec.core I).length) I.n (bodyCost I cp) :=
      sweepCost_mono _ _ _ _ _ _ hS le_rfl
    have s : sweepCost (Exec.core I).length (I.n * (Exec.core I).length) I.n (bodyCost I cp) ≤
        (Exec.core I).length^(Exec.core I).length *
          (2^14 * (((Exec.core I).length+1)^6 * (I.n+1)^3 + bodyCost I cp)) :=
      sweepCost_le _ _ _
    have s2 : (Exec.core I).length^(Exec.core I).length *
          (2^14 * (((Exec.core I).length+1)^6 * (I.n+1)^3 + bodyCost I cp)) ≤
        (Exec.core I).length^(Exec.core I).length *
          (2^14 * ((2*k+1)^6 * (I.n+1)^5 + (2^15 * ((2*k+1)^6 * (I.n+1)^5) + cp))) :=
      Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl s1)
    have s3 : (Exec.core I).length^(Exec.core I).length *
          (2^14 * ((2*k+1)^6 * (I.n+1)^5 + (2^15 * ((2*k+1)^6 * (I.n+1)^5) + cp))) ≤
        (2*k)^(2*k) *
          (2^14 * ((2*k+1)^6 * (I.n+1)^5 + (2^15 * ((2*k+1)^6 * (I.n+1)^5) + cp))) :=
      Nat.mul_le_mul hpow le_rfl
    have e4'' : ∀ (X cp : ℕ), 2^14 * (X + (2^15 * X + cp)) ≤ 2^30 * X + 2^14 * cp := by
      intro X cp
      poly_le
    have e4' := e4'' ((2*k+1)^6 * (I.n+1)^5) cp
    have e4 : (2*k)^(2*k) *
          (2^14 * ((2*k+1)^6 * (I.n+1)^5 + (2^15 * ((2*k+1)^6 * (I.n+1)^5) + cp))) ≤
        (2*k)^(2*k) * (2^30 * ((2*k+1)^6 * (I.n+1)^5) + 2^14 * cp) :=
      Nat.mul_le_mul le_rfl e4'
    exact (((m.trans s).trans s2).trans s3).trans e4
  -- the cleanup
  have a4 : (ids (Exec.core I)).sum + (Exec.core I).length*(Exec.core I).length +
      3*(Exec.core I).length + 4 ≤ (2*k)^(2*k) * (2^4 * ((2*k+1)^6 * (I.n+1)^5)) := by
    have h2 : (Exec.core I).length*(Exec.core I).length + 3*(Exec.core I).length + 4 ≤
        5 * (2*k+1)^2 := by
      have h3 : 3 * (Exec.core I).length ≤ 3 * (2*k) := Nat.mul_le_mul_left (3) hh
      have hsq : (Exec.core I).length*(Exec.core I).length ≤ (2*k+1)^2 :=
        ((Nat.mul_le_mul hh hh).trans
          (Nat.mul_le_mul (show 2*k ≤ 2*k+1 by omega) (show 2*k ≤ 2*k+1 by omega))).trans
          (le_of_eq (show (2*k+1)*(2*k+1) = (2*k+1)^2 by ring))
      have h4 : (2*k+1)^2 + 3*(2*k) + 4 ≤ 5 * (2*k+1)^2 := by poly_le
      omega
    have h6 : (I.n+1) * (2*k+1) + 5 * (2*k+1)^2 ≤ 9 * ((2*k+1)^6 * (I.n+1)^5) := by
      have h7 : (I.n+1) * (2*k+1) ≤ (I.n+1) * (2*k+1)^2 := Nat.mul_le_mul le_rfl (pow2_le (2*k+1))
      have h8 : (I.n+1) * (2*k+1)^2 ≤ (2*k+1)^6 * (I.n+1)^5 := by
        calc (I.n+1) * (2*k+1)^2 ≤ (I.n+1) * (2*k+1)^6 :=
            Nat.mul_le_mul le_rfl (pow_mono 2 6 (by decide) (by decide) (2*k+1))
          _ = (2*k+1)^6 * (I.n+1) := by ring
          _ ≤ (2*k+1)^6 * (I.n+1)^5 := Nat.mul_le_mul le_rfl (pow5_le (I.n+1))
      have h9 : 5 * (2*k+1)^2 ≤ 5 * ((2*k+1)^6 * (I.n+1)^5) := Nat.mul_le_mul le_rfl hK6'
      calc (I.n+1) * (2*k+1) + 5 * (2*k+1)^2
          ≤ (2*k+1)^6 * (I.n+1)^5 + 5 * ((2*k+1)^6 * (I.n+1)^5) := Nat.add_le_add (h7.trans h8) h9
        _ = 6 * ((2*k+1)^6 * (I.n+1)^5) := by ring
        _ ≤ 9 * ((2*k+1)^6 * (I.n+1)^5) :=
          Nat.mul_le_mul_right ((2*k+1)^6 * (I.n+1)^5) (show (6:ℕ) ≤ 9 by decide)
    have h10 : (ids (Exec.core I)).sum + 5 * (2*k+1)^2 ≤ (I.n+1) * (2*k+1) + 5 * (2*k+1)^2 :=
      Nat.add_le_add hK8 le_rfl
    have h11 : (2*k)^(2*k) * (9 * ((2*k+1)^6 * (I.n+1)^5)) ≤
        (2*k)^(2*k) * (2^4 * ((2*k+1)^6 * (I.n+1)^5)) :=
      Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right ((2*k+1)^6 * (I.n+1)^5) (show (9:ℕ) ≤ 2^4 by decide))
    calc (ids (Exec.core I)).sum + (Exec.core I).length*(Exec.core I).length +
        3*(Exec.core I).length + 4
        = (ids (Exec.core I)).sum +
          ((Exec.core I).length*(Exec.core I).length + 3*(Exec.core I).length + 4) := by ring
      _ ≤ (ids (Exec.core I)).sum + 5 * (2*k+1)^2 := Nat.add_le_add_left h2 _
      _ ≤ (I.n+1) * (2*k+1) + 5 * (2*k+1)^2 := h10
      _ ≤ 9 * ((2*k+1)^6 * (I.n+1)^5) := h6
      _ ≤ (2*k)^(2*k) * (9 * ((2*k+1)^6 * (I.n+1)^5)) := le_mul_pow2k k _
      _ ≤ (2*k)^(2*k) * (2^4 * ((2*k+1)^6 * (I.n+1)^5)) := h11
  have h1 : (2^16 + 2^7 + 2^30 + 2^4) * ((2*k+1)^6 * (I.n+1)^5) + 2^14 * cp ≤
      2^31 * ((2*k+1)^6 * (I.n+1)^5 + cp) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (show 2^16 + 2^7 + 2^30 + 2^4 ≤ 2^31 by norm_num))
      (Nat.mul_le_mul_right cp (show (2^14 : ℕ) ≤ 2^31 by norm_num))
  have sumeq' : ∀ (P X cp : ℕ),
      ((P * (2^16 * X) + P * (2^7 * X)) + P * (2^30 * X + 2^14 * cp)) + P * (2^4 * X) =
        P * ((2^16 + 2^7 + 2^30 + 2^4) * X + 2^14 * cp) := by
    intro P X cp
    ring
  have sumeq := sumeq' ((2*k)^(2*k)) ((2*k+1)^6 * (I.n+1)^5) cp
  have last : (2*k)^(2*k) * (2^31 * ((2*k+1)^6 * (I.n+1)^5 + cp)) ≤
      ((2*k)^(2*k) + 1) * (2^31 * ((2*k+1)^6 * (I.n+1)^5 + cp)) :=
    Nat.mul_le_mul (Nat.le_succ _) le_rfl
  unfold ordersCost
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a1 a2) a3) a4).trans ?_
  rw [sumeq]
  exact (Nat.mul_le_mul le_rfl h1).trans last

end Bounds

/-! ### Natural terms -/

section Terms
variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [DecidableLT V]

/-- The term of a core order as a natural number: the number of boards of the
order, each labeled once. -/
noncomputable def fixedNat (c : List V) : ℕ :=
  Nat.card (HasseCounting.Board (fun i x => Exec.accept c i (Exec.kind c x) = true))

/-- It is the evaluator's term. -/
theorem fixedNat_eq (c : List V) : (fixedNat c : ℚ) = Exec.fixed c := by
  rw [Exec.fixed_eq]
  simp only [fixedNat, HasseCounting.fixedSolve, HasseCounting.labeled_solve, HasseCounting.allows,
    HasseCounting.typeOf, Exec.accept, Exec.kind, Equiv.symm_apply_apply]

/-- The evaluator's total is the sum of the natural terms of the core orders. -/
theorem terms_eq (I : Input) :
    ∑ j ∈ Finset.range (rounds I),
      (if valid I j then fixedNat (pick (Exec.core I) (tuple I j)) else 0 : ℕ) = count I := by
  have e : ((∑ j ∈ Finset.range (rounds I),
      if valid I j then fixedNat (pick (Exec.core I) (tuple I j)) else 0 : ℕ) : ℚ) = (count I : ℚ) := by
    rw [Nat.cast_sum]
    have s : ∀ j ∈ Finset.range (rounds I),
        ((if valid I j then fixedNat (pick (Exec.core I) (tuple I j)) else 0 : ℕ) : ℚ) =
          if valid I j then Exec.fixed (pick (Exec.core I) (tuple I j)) else 0 := by
      intro j _
      split <;> simp [fixedNat_eq]
    rw [Finset.sum_congr rfl s, ← Loop.total_eq, Exec.total_eq]
  exact Nat.cast_injective e

end Terms

/-! ### The order stage with natural terms -/

section Stage
variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Adding the residue of a width to a number does not change its word. -/
theorem enc_mod_add (W : ℕ) (x y : ℤ) : enc W (x % 2^W + y) = enc W (x + y) := by
  unfold enc
  congr 1
  rw [Int.emod_add_emod x (2^W) y]

/-- The word of the sum of a natural and the value read from a word. -/
theorem enc_value_add (W : ℕ) (x : ℤ) (y : ℕ) : enc W ((value (enc W x) : ℤ) + y) = enc W (x + y) := by
  rw [value_enc]
  exact enc_mod_add W x y

/-- The consumer action of a round: add the term `g j` to the accumulator word. -/
def addTerm (W : ℕ) (g : ℕ → ℕ) : ℕ → List Bool → List Bool :=
  fun j y => enc W ((value y : ℤ) + (g j : ℤ))

theorem addTerm_enc (W : ℕ) (g : ℕ → ℕ) (j : ℕ) (x : ℤ) :
    addTerm W g j (enc W x) = enc W (x + (g j : ℤ)) :=
  enc_value_add W x (g j)

/-- The store at the start of round `j` of the order stage begun on `s`: the
ready store of the loop with the tuple of the round. -/
def roundStore (r : Reg → K) (I : Input) (s : Store K) (j : ℕ) : Store K :=
  (Loop.start r I s)[r .word ↦ ulist (if j < rounds I then tuple I j else tuple I 0)]

theorem stage_roundStore (r : Reg → K) (I : Input) (s : Store K) (Acc : K)
    (f : ℕ → List Bool → List Bool) (j : ℕ) (y : List Bool) :
    (Loop.stage r I (Loop.start r I s) Acc f j)[Acc ↦ y] = (roundStore r I s j)[Acc ↦ y] := by
  simp [Loop.stage, roundStore, Function.update_idem]

/-- The loop's start store leaves the accumulator alone. -/
theorem start_other (r : Reg → K) (I : Input) (s : Store K) (Acc : K) (hA : ∀ x, r x ≠ Acc) :
    Loop.start r I s Acc = s Acc := by
  rw [Loop.start, Function.update_of_ne (Ne.symm (hA .size)),
    Function.update_of_ne (Ne.symm (hA .bound)), Function.update_of_ne (Ne.symm (hA .word)),
    Function.update_of_ne (Ne.symm (hA .core))]

/-- The store of round `j` as the consumer sees it: the loop's store with the
tuple of the round and the accumulator after the earlier rounds. -/
theorem stage_store (r : Reg → K) (I : Input) (s : Store K) (Acc : K) (hA : ∀ x, r x ≠ Acc)
    (f : ℕ → List Bool → List Bool) (j : ℕ) (C : List Bool) :
    (Loop.stage r I (Loop.start r I s) Acc f j)[r .census ↦ C] =
      ((roundStore r I s j)[r .census ↦ C])[Acc ↦ Loop.acc I f (s Acc) j] := by
  have h1 : Loop.start r I s Acc = s Acc := start_other r I s Acc hA
  have h2 : (Loop.stage r I (Loop.start r I s) Acc f j)[Acc ↦ Loop.acc I f (s Acc) j] =
      Loop.stage r I (Loop.start r I s) Acc f j := by
    simp [Loop.stage, h1, Function.update_idem]
  have h3 : Loop.stage r I (Loop.start r I s) Acc f j =
      (roundStore r I s j)[Acc ↦ Loop.acc I f (s Acc) j] := by
    rw [← h2]
    exact stage_roundStore r I s Acc f j (Loop.acc I f (s Acc) j)
  rw [h3, Function.update_comm (Ne.symm (hA .census))]

/-- The accumulator after `j` rounds of adding the terms `g` in a word. -/
theorem acc_enc (I : Input) (W : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    Loop.acc I (addTerm W g) (enc W 0) j =
      enc W ((∑ i ∈ Finset.range j, if valid I i then g i else 0 : ℕ) : ℤ) := by
  rw [Loop.acc_sum I (enc W) (fun i => (g i : ℤ)) (addTerm_enc W g) 0 j]
  congr 1
  rw [Nat.cast_sum, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp_all

variable {r : Reg → K}

/-- The order stage from the encoded input, with a consumer that adds a natural
term `g j` to the accumulator word in every round on a core order. -/
theorem orders_terms (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Loop.Encoded r I s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) (W : ℕ) (g : ℕ → ℕ)
    {ck : ℕ} (h0 : s Acc = enc W 0)
    (hk : ∀ j < rounds I, valid I j = true → ∀ x : ℕ,
      RunsLE k ((roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W x])
        ((roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W (x + g j)]) ck) :
    RunsLE (Loop.ordersFlow r k) s
      (s[Acc ↦ enc W ((∑ j ∈ Finset.range (rounds I), if valid I j then g j else 0 : ℕ) : ℤ)])
      (Loop.ordersCost I ck) := by
  have key : RunsLE (Loop.ordersFlow r k) s (s[Acc ↦ Loop.acc I (addTerm W g) (s Acc) (rounds I)])
      (Loop.ordersCost I ck) := Loop.orders_runs hr hs hA (addTerm W g) ?_
  · rw [h0, acc_enc I W g (rounds I)] at key
    exact key
  · intro j hj hv
    rw [stage_store r I s Acc hA (addTerm W g) j (ulist (roundCensus I j)), h0,
      acc_enc I W g j, addTerm_enc W g j _]
    simp only [Function.update_idem]
    exact hk j hj hv _

/-- The order stage from the encoded input, with a consumer that adds the
evaluator's term of the core order to the accumulator word, leaves the count. -/
theorem orders_count (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Loop.Encoded r I s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) (W : ℕ) {ck : ℕ}
    (h0 : s Acc = enc W 0)
    (hk : ∀ j < rounds I, valid I j = true → ∀ x : ℕ,
      RunsLE k ((roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W x])
        (((roundStore r I s j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ enc W (x + fixedNat (pick (Exec.core I) (tuple I j)))]) ck) :
    RunsLE (Loop.ordersFlow r k) s (s[Acc ↦ enc W (count I)]) (Loop.ordersCost I ck) := by
  have key := orders_terms hr hs hA W _ h0 hk
  rw [terms_eq I] at key
  exact key

end Stage

/-! ### The consumer and the controller -/

section Controller
variable {K : Type} [DecidableEq K] {r : Reg → Port K} {Acc : Port K}

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- The consumer of the order stage. `pre` runs from the encoded input, `round`
is the body of a round on a core order, and `post` runs after the loop and
returns to the encoded input with the total on the accumulator. -/
structure Consumer (K : Type) [DecidableEq K] (r : Reg → Port K) (Acc : Port K) : Type 1 where
  /-- The preparation, from the encoded input. -/
  pre : Flow (Port K)
  /-- The body of one round on a core order. -/
  round : Flow (Port K)
  /-- The cleanup after the loop. -/
  post : Flow (Port K)
  /-- The width of the accumulator word, from the number of labels. -/
  width : ℕ → ℕ
  /-- The store after the preparation. -/
  ready : Input → Store (Port K)
  preCost : Input → ℕ
  roundCost : Input → ℕ
  postCost : Input → ℕ
  /-- The accumulator word holds the total exactly. -/
  width_ok : ∀ I : Input, (Exec.total I).num.toNat < 2^(width I.n)
  pre_runs : ∀ I : Input, RunsLE pre (start I) (ready I) (preCost I)
  ready_encoded : ∀ I : Input, Loop.Encoded r I (ready I)
  ready_zero : ∀ I : Input, ready I Acc = enc (width I.n) 0
  round_runs : ∀ (I : Input) (j : ℕ), j < rounds I → valid I j = true → ∀ x : ℕ,
      RunsLE round
        (((roundStore r I (ready I) j)[r .census ↦ ulist (roundCensus I j)])[Acc ↦ enc (width I.n) x])
        (((roundStore r I (ready I) j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ enc (width I.n) (x + fixedNat (pick (Exec.core I) (tuple I j)))])
        (roundCost I)
  post_runs : ∀ I : Input,
      RunsLE post ((ready I)[Acc ↦ enc (width I.n) ((Exec.total I).num.toNat)])
        ((start I)[Acc ↦ enc (width I.n) ((Exec.total I).num.toNat)]) (postCost I)

/-- The controller: the preparation, the order stage, the cleanup, and the
readout of the accumulator onto the output port. -/
def bodyOf (r : Reg → Port K) (Acc : Port K) (pre round post : Flow (Port K)) : Flow (Port K) :=
  .seq pre (.seq (Loop.ordersFlow r round) (.seq post (.seq (dropAll (r .table))
    (.seq (dropAll (r .width)) (moveAll Acc .value)))))

/-- The controller of a consumer. -/
def body (r : Reg → Port K) (Acc : Port K) (c : Consumer K r Acc) : Flow (Port K) :=
  bodyOf r Acc c.pre c.round c.post

/-- The transitions of the controller, as the sum of its parts: the two scans of
the encoded input and the reversal of the accumulator word included. -/
def cost (r : Reg → Port K) (Acc : Port K) (c : Consumer K r Acc) (I : Input) : ℕ :=
  c.preCost I + ordersCost I (c.roundCost I) + c.postCost I + ((comparisonBits I).length + 1) +
    (I.n + 1) + (enc (c.width I.n) ((Exec.total I).num.toNat)).length + 1

/-- The evaluator's total is a natural. -/
theorem total_nat (I : Input) : (Exec.total I).num.toNat = count I := by
  rw [Exec.total_eq, Rat.num_natCast, Int.toNat_natCast]

/-- The controller runs from the encoded input to the halted layout: every port
stack empty but the output port, which holds the reversed accumulator word. -/
theorem body_runs (r : Reg → Port K) (Acc : Port K) (hr : Function.Injective r)
    (hw : r .width = .size) (ht : r .table = .source) (hA : ∀ x, r x ≠ Acc)
    (hAcc : ∃ a, Acc = .work a) (c : Consumer K r Acc) (I : Input) :
    RunsLE (body r Acc c) (start I)
      (slots List.nil List.nil ((enc (c.width I.n) (count I)).reverse) List.nil)
      (cost r Acc c I) := by
  obtain ⟨a, rfl⟩ := hAcc
  have hAv : Port.work a ≠ Port.value := by simp
  have hn : enc (c.width I.n) ((Exec.total I).num.toNat) = enc (c.width I.n) (count I) := by
    congr 1
    rw [total_nat]
  have h1 := c.pre_runs I
  have h2 := orders_count hr (c.ready_encoded I) hA _ (c.ready_zero I) (c.round_runs I)
  have h3 := c.post_runs I
  rw [hn] at h3
  have d1 : Runs (dropAll (r .table)) ((start I)[Port.work a ↦ enc (c.width I.n) (count I)])
      (((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])
      ((comparisonBits I).length + 1) := by
    have h : ((start I)[Port.work a ↦ enc (c.width I.n) (count I)]) (r .table) = comparisonBits I := by
      simp [start, slots, ht]
    exact dropAll_eq _ h
  have d2 : Runs (dropAll (r .width))
      (((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])
      ((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
      ((unary I.n).length + 1) := by
    have h : (((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []]) (r .width) =
        unary I.n := by
      simp [start, slots, ht, hw, unary]
    exact dropAll_eq (unary I.n) h
  have d3 : Runs (moveAll (Port.work a) .value)
      ((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
      (((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
        [Port.work a ↦ []][.value ↦ (enc (c.width I.n) (count I)).reverse ++ []])
      ((enc (c.width I.n) (count I)).length + 1) := by
    have h : ((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
        (Port.work a) = enc (c.width I.n) (count I) := by
      simp [start, ht, hw]
    have hv : ((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
        Port.value = [] := by
      simp [start, slots, ht, hw]
    have m := moveAll_eq hAv _ h
    rw [hv] at m
    exact m
  have last : (((((start I)[Port.work a ↦ enc (c.width I.n) (count I)])[r .table ↦ []])[r .width ↦ []])
      [Port.work a ↦ []][.value ↦ (enc (c.width I.n) (count I)).reverse ++ []]) =
      slots List.nil List.nil ((enc (c.width I.n) (count I)).reverse) List.nil := by
    funext k
    cases k with
    | source => simp [slots, start, ht, hw]
    | size => simp [slots, start, ht, hw]
    | value => simp [slots, start, ht, hw]
    | output => simp [slots, start, ht, hw]
    | work a' =>
      by_cases h : a' = a
      · simp [slots, start, ht, hw, h]
      · simp [slots, start, ht, hw, h, Port.work.injEq]
  have d12 := (d1.le le_rfl).seq ((d2.le le_rfl).seq (d3.le le_rfl))
  have hchain := h1.seq (h2.seq (h3.seq d12))
  refine hchain.congr rfl ?_ ?_
  · rw [last]
  · unfold cost
    rw [total_nat, enc_length, length_unary]
    omega

variable (K' : Type)

/-- A flow whose first transition is one of its own, not a jump to the continuation. -/
inductive Headed : Flow K' → Prop where
  | step (c) : Headed (.step c)
  | seq_left (p q) : Headed p → Headed (.seq p q)
  | seq_right (p q) : Headed q → Headed (.seq p q)
  | test (c p q) : Headed (.test c p q)
  | loop (c p) : Headed (.loop c p)
  | call (S E : Type) [Fintype S] [Fintype E] (r : Routine K' S E) (s : S) (k : E → Flow K') :
      Headed (.call r s k)

/-- Every flow other than `nop` has a first label of its own, or jumps to the
continuation. -/
theorem Flow.entry_of (K' L : Type) : ∀ (F : Flow K') (ι : F.Lbl → L) (n : L),
    (∃ e : F.Lbl, F.entry ι n = ι e) ∨ F.entry ι n = n := by
  intro F
  induction F with
  | nop => intro ι n; exact Or.inr rfl
  | step c => intro ι n; exact Or.inl ⟨(), rfl⟩
  | seq p q ihp ihq =>
    intro ι n
    rcases ihp (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n) with ⟨e, h⟩ | h
    · refine Or.inl ⟨.inl e, ?_⟩
      show p.entry (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n) = ι (.inl e)
      rw [h]
    · rcases ihq (fun y => ι (.inr y)) n with ⟨e, h'⟩ | h'
      · refine Or.inl ⟨.inr e, ?_⟩
        show p.entry (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n) = ι (.inr e)
        rw [h, h']
      · refine Or.inr ?_
        show p.entry (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n) = n
        rw [h, h']
  | test c p q _ _ => intro ι n; exact Or.inl ⟨.inl (), rfl⟩
  | loop c p _ => intro ι n; exact Or.inl ⟨.inl (), rfl⟩
  | @call S E _ _ r s k _ => intro ι n; exact Or.inl ⟨.inl s, rfl⟩

omit [DecidableEq K] in
/-- A headed flow has a first label of its own. -/
theorem Flow.entry_headed : ∀ (F : Flow (Port K)) (_h : Headed (Port K) F) (ι : F.Lbl → Label L) (n : Label L),
    ∃ e : F.Lbl, F.entry ι n = ι e := by
  intro F
  induction F with
  | nop => intro h; cases h
  | step c => intro _ ι n; exact ⟨(), rfl⟩
  | seq p q ihp ihq =>
    intro h ι n
    have hgoale : p.entry (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n) =
        (p.seq q).entry ι n := rfl
    cases h with
    | seq_left _ _ hp =>
      obtain ⟨e, he⟩ := ihp hp (fun x => ι (.inl x)) (q.entry (fun y => ι (.inr y)) n)
      exact ⟨.inl e, by rw [← hgoale, he]⟩
    | seq_right _ _ hq =>
      rcases Flow.entry_of (Port K) (Label L) p (fun x => ι (.inl x))
        (q.entry (fun y => ι (.inr y)) n) with ⟨e, he⟩ | he
      · exact ⟨.inl e, by rw [← hgoale, he]⟩
      · obtain ⟨e, hqe⟩ := ihq hq (fun y => ι (.inr y)) n
        exact ⟨.inr e, by rw [← hgoale, he, hqe]⟩
  | test c p q _ _ => intro _ ι n; exact ⟨.inl (), rfl⟩
  | loop c p _ => intro _ ι n; exact ⟨.inl (), rfl⟩
  | @call S E _ _ r s k _ => intro _ ι n; exact ⟨.inl s, rfl⟩

/-- The body of the controller is headed. -/
theorem body_headed (r : Reg → Port K) (Acc : Port K) (c : Consumer K r Acc) :
    Headed (Port K) (body r Acc c) := by
  unfold body bodyOf
  refine Headed.seq_right _ _ (Headed.seq_right _ _ (Headed.seq_right _ _
    (Headed.seq_right _ _ (Headed.seq_right _ _ ?_))))
  exact Headed.loop _ _

/-- The body of the controller has an entry label. -/
theorem entry_of (r : Reg → Port K) (Acc : Port K) (c : Consumer K r Acc) :
    ∃ e : (body r Acc c).Lbl, (body r Acc c).entry Label.body Label.trim = Label.body e :=
  Flow.entry_headed _ (body_headed r Acc c) Label.body Label.trim

/-- The controller computes the count within the bound on its cost. -/
theorem computes_of_consumer (r : Reg → Port K) (Acc : Port K) (hr : Function.Injective r)
    (hw : r .width = .size) (ht : r .table = .source) (hA : ∀ x, r x ≠ Acc)
    (hAcc : ∃ a, Acc = .work a) (c : Consumer K r Acc) (f : ℕ → ℕ) (d : ℕ)
    (hcost : ∀ I k, hasCoverAtMost I k →
      cost r Acc c I + c.width I.n ≤ f k * ((encodeInput I).length + 1)^d) :
    ∃ entry, Computes entry (body r Acc c).body f d := by
  obtain ⟨entry, he⟩ := entry_of r Acc c
  refine ⟨entry, fun I k hk => ?_⟩
  obtain ⟨n, hn, tr⟩ := body_runs r Acc hr hw ht hA hAcc c I
  refine ⟨n, enc (c.width I.n) (count I), ?_, ?_, ?_⟩
  · exact Flow.framed_trace _ entry he tr
  · have e := value_enc (c.width I.n) (count I : ℤ)
    rw [Int.emod_eq_of_lt (by positivity) (by
      have h := c.width_ok I
      rw [total_nat] at h
      exact_mod_cast h)] at e
    exact_mod_cast e
  · rw [enc_length]
    exact (Nat.add_le_add_right hn _).trans ((Nat.add_le_add_right le_rfl _).trans (hcost I k hk))

end Controller

/-! ### The headline -/

section Headline
variable {K : Type} [DecidableEq K]

/-- The exponent of the uniform bound for a consumer whose rounds cost at most
`rc k (L+1)^e` and whose other parts and width cost at most `pf k (L+1)^pd`. -/
def exponent (e pd : ℕ) : ℕ := max (max 4 e) (pd+2)

/-- The factor of the uniform bound for such a consumer. -/
def factor (rc pf : ℕ → ℕ) (k : ℕ) : ℕ := ordFactor k (rc k) + 7 * pf k + 2^7

theorem ordFactor_primitive (rc : ℕ → ℕ) (hrc : Nat.Primrec rc) :
    Nat.Primrec (fun k => ordFactor k (rc k)) := by
  have c := Nat.Primrec.const
  have x := Nat.Primrec.id
  have c2k : Nat.Primrec fun k => (2*k)^(2*k) :=
    HasseCounting.power (HasseCounting.times (c 2) x) (HasseCounting.times (c 2) x)
  have cK6 : Nat.Primrec fun k => (2*k+1)^6 :=
    HasseCounting.power (HasseCounting.plus (HasseCounting.times (c 2) x) (c 1)) (c 6)
  exact HasseCounting.times (HasseCounting.plus c2k (c 1))
    (HasseCounting.times (c (2^31)) (HasseCounting.plus cK6 hrc))

theorem factor_primitive (rc pf : ℕ → ℕ) (hrc : Nat.Primrec rc) (hpf : Nat.Primrec pf) :
    Nat.Primrec (factor rc pf) := by
  have c := Nat.Primrec.const
  have cO := ordFactor_primitive rc hrc
  have h7 : Nat.Primrec fun k => 7 * pf k := HasseCounting.times (c 7) hpf
  exact HasseCounting.plus (HasseCounting.plus cO h7) (c (2^7))

/-- Summing the parts of the bound: the order stage, the consumer's other parts
and width, and the scans of the input. -/
theorem parts_le (o p w c X E pd : ℕ) (hX : 1 ≤ X) (hpd : pd ≤ E) (h2 : 2 ≤ E) (hc : c ≤ 2^7)
    (hw : w ≤ p * X^pd) :
    o * X^E + ((p * X^pd + w) + c * X^2) ≤ (o + 7 * p + 2^7) * X^E := by
  have hp : p * X^pd ≤ p * X^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hpd)
  have h2' : c * X^2 ≤ c * X^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h2)
  calc o * X^E + ((p * X^pd + w) + c * X^2)
      ≤ o * X^E + ((p * X^E + w) + c * X^E) :=
        Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add_right hp _) h2')
    _ ≤ o * X^E + ((p * X^E + p * X^E) + c * X^E) :=
        Nat.add_le_add le_rfl (Nat.add_le_add_right (Nat.add_le_add_left (hw.trans hp) _) _)
    _ = (o + 2 * p + c) * X^E := by ring
    _ ≤ (o + 7 * p + 2^7) * X^E := Nat.mul_le_mul_right _ (by omega)

/-- The cost of the controller is at most `factor rc pf k (L+1)^(exponent e pd)`
when the rounds cost at most `rc k (L+1)^e`, the other parts and the width at
most `pf k (L+1)^pd`, and the core has at most `2k` entries. -/
theorem cost_bound (r : Reg → Port K) (Acc : Port K) (c : Consumer K r Acc)
    (rc pf : ℕ → ℕ) (e pd : ℕ)
    (I : Input) {k : ℕ} (h : hasCoverAtMost I k)
    (hround : c.roundCost I ≤ rc k * ((encodeInput I).length + 1)^e)
    (hpre : c.preCost I + c.postCost I + c.width I.n ≤ pf k * ((encodeInput I).length + 1)^pd) :
    cost r Acc c I + c.width I.n ≤ factor rc pf k * ((encodeInput I).length + 1)^(exponent e pd) := by
  have hL1 : 1 ≤ (encodeInput I).length + 1 := by omega
  have hE1 : 4 ≤ exponent e pd := by unfold exponent; omega
  have hE2 : e ≤ exponent e pd := by unfold exponent; omega
  have hE3 : pd ≤ exponent e pd := by unfold exponent; omega
  have hE4 : 2 ≤ exponent e pd := by unfold exponent; omega
  have p5 : (I.n + 1)^5 ≤ ((encodeInput I).length + 1)^(exponent e pd) :=
    (labels_odd_le I 2).trans (Nat.pow_le_pow_right hL1 hE1)
  have pe : rc k * ((encodeInput I).length + 1)^e ≤
      rc k * ((encodeInput I).length + 1)^(exponent e pd) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hE2)
  have ppd : pf k * ((encodeInput I).length + 1)^pd ≤
      pf k * ((encodeInput I).length + 1)^(exponent e pd) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hE3)
  -- the order stage
  have inner : (2*k+1)^6 * (I.n+1)^5 + c.roundCost I ≤
      ((2*k+1)^6 + rc k) * ((encodeInput I).length + 1)^(exponent e pd) :=
    calc (2*k+1)^6 * (I.n+1)^5 + c.roundCost I
        ≤ (2*k+1)^6 * (I.n+1)^5 + rc k * ((encodeInput I).length + 1)^e :=
          Nat.add_le_add_left hround _
      _ ≤ (2*k+1)^6 * ((encodeInput I).length + 1)^(exponent e pd) +
          rc k * ((encodeInput I).length + 1)^(exponent e pd) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ p5) pe
      _ = ((2*k+1)^6 + rc k) * ((encodeInput I).length + 1)^(exponent e pd) :=
        (Nat.add_mul _ _ _).symm
  have ho' : ordersCost I (c.roundCost I) ≤ ordFactor k (rc k) *
      ((encodeInput I).length + 1)^(exponent e pd) := by
    calc ordersCost I (c.roundCost I)
        ≤ ((2*k)^(2*k) + 1) * (2^31 * ((2*k+1)^6 * (I.n+1)^5 + c.roundCost I)) :=
          ordersCost_le I h
      _ ≤ ((2*k)^(2*k) + 1) * (2^31 * (((2*k+1)^6 + rc k) *
          ((encodeInput I).length + 1)^(exponent e pd))) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul_left (2^31) inner)
      _ = (((2*k)^(2*k) + 1) * (2^31 * ((2*k+1)^6 + rc k))) *
          ((encodeInput I).length + 1)^(exponent e pd) := by ring
      _ = ordFactor k (rc k) * ((encodeInput I).length + 1)^(exponent e pd) := by
        rw [ordFactor]
  -- the whole controller
  have hn : (comparisonBits I).length = I.n * I.n := by
    simp [comparisonBits, Exec.matrix_flat]
  have hsmall : (comparisonBits I).length + (I.n + 1) + 2 ≤
      2^7 * ((encodeInput I).length + 1)^2 := by
    rw [hn, HasseVertexCoverFPT.input_length]
    poly_le
  have hw : c.width I.n ≤ pf k * ((encodeInput I).length + 1)^pd :=
    (show c.width I.n ≤ c.preCost I + c.postCost I + c.width I.n by omega).trans hpre
  have hfinal := parts_le (ordFactor k (rc k)) (pf k) (c.width I.n) (2^7)
    ((encodeInput I).length + 1) (exponent e pd) pd hL1 hE3 hE4 (le_rfl) hw
  calc cost r Acc c I + c.width I.n
      = (c.preCost I + c.postCost I + c.width I.n) + ordersCost I (c.roundCost I) +
        ((comparisonBits I).length + (I.n + 1) + 2) + c.width I.n := by
          unfold cost
          rw [enc_length]
          ring
    _ ≤ pf k * ((encodeInput I).length + 1)^pd +
        ordFactor k (rc k) * ((encodeInput I).length + 1)^(exponent e pd) +
        ((comparisonBits I).length + (I.n + 1) + 2) + c.width I.n :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpre ho') le_rfl) le_rfl
    _ ≤ pf k * ((encodeInput I).length + 1)^pd +
        ordFactor k (rc k) * ((encodeInput I).length + 1)^(exponent e pd) +
        2^7 * ((encodeInput I).length + 1)^2 + c.width I.n :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl le_rfl) hsmall) le_rfl
    _ = ordFactor k (rc k) * ((encodeInput I).length + 1)^(exponent e pd) +
        ((pf k * ((encodeInput I).length + 1)^pd + c.width I.n) +
        2^7 * ((encodeInput I).length + 1)^2) := by ring
    _ ≤ (ordFactor k (rc k) + 7 * pf k + 2^7) * ((encodeInput I).length + 1)^(exponent e pd) :=
      hfinal
    _ = factor rc pf k * ((encodeInput I).length + 1)^(exponent e pd) := by
      unfold factor
      rfl

section
variable [Fintype K] (r : Reg → Port K) (Acc : Port K)
    (hr : Function.Injective r)
    (hw : r .width = .size) (ht : r .table = .source) (hA : ∀ x, r x ≠ Acc)
    (hAcc : ∃ a, Acc = .work a) (c : Consumer K r Acc) (rc pf : ℕ → ℕ) (e pd : ℕ)
    (hrc : Nat.Primrec rc) (hpf : Nat.Primrec pf)
    (hround : ∀ I k, hasCoverAtMost I k → c.roundCost I ≤ rc k * ((encodeInput I).length + 1)^e)
    (hpre : ∀ I k, hasCoverAtMost I k →
      c.preCost I + c.postCost I + c.width I.n ≤ pf k * ((encodeInput I).length + 1)^pd)
include r Acc hr hw ht hA hAcc c rc pf e pd hrc hpf hround hpre

/-- A consumer of the order stage with costs of the stated shape yields the
headline. A single machine returns the count within
`factor rc pf k (L+1)^(exponent e pd)` body transitions. The protocol
adds two to the multiplier. -/
theorem time_of_consumer : BooleanTime (max 1 (exponent e pd)) := by
  have hf := factor_primitive rc pf hrc hpf
  have hc := computes_of_consumer r Acc hr hw ht hA hAcc c (factor rc pf) (exponent e pd)
    (fun I k hk => cost_bound r Acc c rc pf e pd I hk (hround I k hk) (hpre I k hk))
  obtain ⟨entry, hc⟩ := hc
  exact time_of_computes (entry := entry) (p := (body r Acc c).body) hf hc

theorem headline_of_consumer : HasseCoverCountingFPT :=
  (time_of_consumer r Acc hr hw ht hA hAcc c
    rc pf e pd hrc hpf hround hpre).original

end

end Headline

end HasseCounting.Stack.Ctrl
