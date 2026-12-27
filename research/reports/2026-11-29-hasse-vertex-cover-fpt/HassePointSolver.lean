import HasseScale

/-! The evaluation stage now needs only a bounded single-sample solver. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT

structure Solver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true →
    Kernel solve (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (time I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * (I.n+1)^degree

noncomputable def Solver.programs (s : Solver) : Programs where
  prepare := prepare
  solve := s.solve
  prepTime := prepTime
  solveTime := s.time
  prep := prepare_correct
  point := s.point
  multiplier := fun k => prepFactor k + s.multiplier k
  prim := plus prepFactor_prim s.prim
  degree := max 3 s.degree
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    have pos : 0 < I.n + 1 := Nat.succ_pos _
    exact Nat.add_le_add
      ((prep_bound I hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_left _ _))))
      ((s.bound I k hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem headline_of_solver (s : Solver) : HasseCoverCountingFPT :=
  headline s.programs


/-- The old two-slot recurrence yields a factorial-scaled integer. The new
sample bank uses its exact quotient, including when there are no labels. -/
theorem empty_numerator (I : Input) (j t : ℕ) (h : Points.order I j = List.nil)
    (ht : t ∈ Reader.retained I) :
    PointEval.Two.numerator (PointEval.Two.entries t) I.n =
      numerator I j t * (I.n.factorial : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have hk : hasCoverAtMost I (Exec.core I).length := by
    refine ⟨selected I,selected_cover I,?_⟩
    rw [(Exec.core_perm I).length_eq,Finset.length_toList,chosen,Finset.card_map]
  have hv := (Reader.sample_pair I j i hi hk).1
  rw [div_one] at hv
  have he := hv.trans (PointEval.Two.round_value I j (Reader.sample I i) h)
  have hf : (I.n.factorial : ℚ) ≠ 0 := by positivity
  have eq := ((eq_div_iff hf).mp he).symm
  have result : PointEval.Two.numerator (PointEval.Two.entries (Reader.sample I i)) I.n =
      numerator I j (Reader.sample I i) * (I.n.factorial : ℤ) := by
    change _ = (Reader.value I j i).num * _
    exact_mod_cast eq
  have hs : Reader.sample I i = (Reader.retained I)[i] := by
    simp [Reader.sample, List.getD, hi]
  rw [hs] at result
  exact result


open Arith Routines
local notation:max v "[" k " ↦ " a "]" => Function.update v k a

def emptyDivisionTicks (w n t : ℕ) :=
  divCost w (decide (PointEval.Two.numerator (PointEval.Two.entries t) n < 0))
    (decide ((n.factorial : ℤ) < 0))

/-- Normalize the prepared two-slot result at the actual sample width. -/
theorem empty_divide_exact (I : Input) (j t : ℕ) (h : Points.order I j = List.nil)
    (ht : t ∈ Reader.retained I) (w : ℕ) (hw : width I = w+1) (v : Store Reg)
    (hl : v alu.lhs = enc (w+1) (PointEval.Two.numerator (PointEval.Two.entries t) I.n))
    (hr : v alu.rhs = enc (w+1) I.n.factorial) (ho : v alu.out = [])
    (hf : v alu.factor = []) (hs : v alu.saved = []) (ha : v alu.result = [])
    (hq : v alu.quo = []) :
    Runs (divFlow alu) v (v[alu.lhs ↦ []][alu.rhs ↦ []][alu.out ↦ enc (w+1) (numerator I j t)])
      (emptyDivisionTicks w I.n t) := by
  let l := (Exec.core I).length
  let m := Reader.scale l * (I.n+1)
  let b := bitBudget (types (2*l)) (4*l+2) I.n
  have hk : hasCoverAtMost I l := by
    refine ⟨selected I,selected_cover I,?_⟩
    rw [show l = _ from (Exec.core_perm I).length_eq,Finset.length_toList,chosen,Finset.card_map]
  have hn : I.n+1 ≤ m := Nat.le_mul_of_pos_left _ (by unfold Reader.scale; omega)
  have hb : b ≤ m^2 := by
    unfold m
    rw [mul_pow]
    refine (bit_budget _ _ _).trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  have he : b + I.n^2 < w := by
    change 8*m^3 = w+1 at hw
    have h1 := Nat.pow_le_pow_left (show I.n ≤ m by omega) 2
    have h2 := Nat.pow_le_pow_right (show 0 < m by omega) (show 2 ≤ 3 by decide)
    have h3 : 0 < m^3 := pow_pos (by omega) _
    omega
  have hp : |numerator I j t| ≤ (2 : ℤ)^b := by
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ht
    have e : Reader.sample I i = t := by
      rw [Reader.sample,List.getD_eq_getElem _ _ hi,eq]
    rw [← e]
    exact (Reader.sample_pair I j i hi hk).2.le
  have hd : |(I.n.factorial : ℤ)| ≤ (2 : ℤ)^(I.n^2) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have hpow := (Nat.factorial_le_pow I.n).trans (Nat.pow_le_pow_left
      (Nat.lt_two_pow_self (n := I.n)).le I.n)
    rw [← pow_mul, ← sq] at hpow
    exact_mod_cast hpow
  have hden : |(I.n.factorial : ℤ)| < (2 : ℤ)^w :=
    hd.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  have eq := empty_numerator I j t h ht
  have hx : |PointEval.Two.numerator (PointEval.Two.entries t) I.n| < (2 : ℤ)^w := by
    rw [eq, abs_mul]
    refine (mul_le_mul hp hd (abs_nonneg _) (by positivity)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ (by decide) he
  exact divFlow_runs alu (by decide) w _ _ _ eq (by positivity) (abs_lt.mp hx).1.le
    (abs_lt.mp hx).2 (abs_lt.mp hden).1.le (abs_lt.mp hden).2 hl hr ho hf hs ha hq

theorem empty_divide (I : Input) (j t : ℕ) (h : Points.order I j = List.nil)
    (ht : t ∈ Reader.retained I) (w : ℕ) (hw : width I = w+1) (v : Store Reg)
    (hl : v alu.lhs = enc (w+1) (PointEval.Two.numerator (PointEval.Two.entries t) I.n))
    (hr : v alu.rhs = enc (w+1) I.n.factorial) (ho : v alu.out = [])
    (hf : v alu.factor = []) (hs : v alu.saved = []) (ha : v alu.result = [])
    (hq : v alu.quo = []) :
    RunsLE (divFlow alu) v (v[alu.lhs ↦ []][alu.rhs ↦ []][alu.out ↦ enc (w+1) (numerator I j t)])
      (15*(w+2) + Div.ticks (w+1) (w+1)) := by
  exact (empty_divide_exact I j t h ht w hw v hl hr ho hf hs ha hq).le (divCost_le _ _ _)

end HasseCounting.Stack.SampleSweep
