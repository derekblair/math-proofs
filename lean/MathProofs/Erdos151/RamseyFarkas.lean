import MathProofs.Erdos151.RamseyInside

/-! A Farkas certificate for linear inequalities in nonnegative
unknowns. Each row reads `coeff · val ≥ bound`. A list of rows with
multipliers refutes the system when the multipliers are nonnegative,
the combined coefficient at every unknown is nonpositive and the
combined bound is positive. The unknowns form a list, so the kernel
evaluates each certificate in time linear in its size. -/
open Finset

namespace Erdos151

/-- One row of a system over unknowns indexed by `ι`. -/
structure FRow (ι : Type u) : Type u where
  /-- The coefficient of each unknown. -/
  coeff : ι → ℤ
  /-- The lower bound on the row. -/
  bound : ℤ

/-- The combined coefficient at one unknown. -/
def Farkas.combinedAt (p : ι) (L : List (FRow ι × ℤ)) : ℤ :=
  (L.map fun e => e.2 * e.1.coeff p).sum

/-- The combined bound. -/
def Farkas.bounds (L : List (FRow ι × ℤ)) : ℤ :=
  (L.map fun e => e.2 * e.1.bound).sum

/-- The combined value of the rows at a valuation. -/
def Farkas.value (U : List ι) (val : ι → ℤ) (L : List (FRow ι × ℤ)) : ℤ :=
  (L.map fun e => e.2 * (U.map fun p => e.1.coeff p * val p).sum).sum

/-- Check one certificate against a list of rows with multipliers. -/
def Farkas.check (U : List ι) (L : List (FRow ι × ℤ)) : Bool :=
  decide (L.all (fun e => 0 ≤ e.2) && U.all (fun p => Farkas.combinedAt p L ≤ 0) &&
    0 < Farkas.bounds L)

theorem List.sum_map_add {ι : Type*} (f g : ι → ℤ) (l : List ι) :
    (l.map fun p => f p + g p).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem List.sum_map_mul {ι : Type*} (m : ℤ) (f : ι → ℤ) (l : List ι) :
    (l.map fun p => m * f p).sum = m * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem List.sum_map_nonpos {ι : Type*} (f : ι → ℤ) (l : List ι) (h : ∀ p ∈ l, f p ≤ 0) :
    (l.map f).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ 0 := h a (List.mem_cons_self ..)
    have hl : (l.map f).sum ≤ 0 := ih fun p m => h p (List.mem_cons_of_mem _ m)
    omega

/-- The combined value is the sum over the unknowns of the combined
coefficients times the values. -/
theorem Farkas.exchange (U : List ι) (val : ι → ℤ) (L : List (FRow ι × ℤ)) :
    Farkas.value U val L = (U.map fun p => Farkas.combinedAt p L * val p).sum := by
  induction L with
  | nil => simp [Farkas.value, Farkas.combinedAt]
  | cons e t ih =>
    have step : e.2 * (U.map fun p => e.1.coeff p * val p).sum =
        (U.map fun p => e.2 * e.1.coeff p * val p).sum := by
      rw [← List.sum_map_mul e.2 _ U, List.map_congr_left]
      intro p _
      ring
    have dist : (U.map fun p => (e.2 * e.1.coeff p + Farkas.combinedAt p t) * val p) =
        (U.map fun p => e.2 * e.1.coeff p * val p + Farkas.combinedAt p t * val p) :=
      List.map_congr_left fun p _ => add_mul _ _ _
    show e.2 * (U.map fun p => e.1.coeff p * val p).sum + Farkas.value U val t =
      (U.map fun p => (e.2 * e.1.coeff p + Farkas.combinedAt p t) * val p).sum
    rw [step, ih, dist, List.sum_map_add]

/-- Each row holding forces the combined bound on the combined value. -/
theorem Farkas.bounds_le_value (U : List ι) (val : ι → ℤ) (L : List (FRow ι × ℤ))
    (hrows : ∀ e ∈ L, e.1.bound ≤ (U.map fun p => e.1.coeff p * val p).sum)
    (hmul : ∀ e ∈ L, 0 ≤ e.2) :
    Farkas.bounds L ≤ Farkas.value U val L := by
  induction L with
  | nil => simp [Farkas.bounds, Farkas.value]
  | cons e t ih =>
    have h1 : e.2 * e.1.bound ≤ e.2 * (U.map fun p => e.1.coeff p * val p).sum :=
      mul_le_mul_of_nonneg_left (hrows e (List.mem_cons_self ..)) (hmul e (List.mem_cons_self ..))
    have h2 : Farkas.bounds t ≤ Farkas.value U val t :=
      ih (fun e' m => hrows e' (List.mem_cons_of_mem _ m)) fun e' m => hmul e' (List.mem_cons_of_mem _ m)
    show e.2 * e.1.bound + Farkas.bounds t ≤
      e.2 * (U.map fun p => e.1.coeff p * val p).sum + Farkas.value U val t
    omega

/-- Nonpositive combined coefficients give a nonpositive combined value. -/
theorem Farkas.value_nonpos (U : List ι) (val : ι → ℤ) (L : List (FRow ι × ℤ))
    (hval : ∀ p ∈ U, 0 ≤ val p) (hc : ∀ p ∈ U, Farkas.combinedAt p L ≤ 0) :
    Farkas.value U val L ≤ 0 := by
  rw [Farkas.exchange]
  exact List.sum_map_nonpos _ U fun p m => mul_nonpos_of_nonpos_of_nonneg (hc p m) (hval p m)

/-- Nonnegative unknowns cannot satisfy a system with a certificate. -/
theorem Farkas.sound (U : List ι) (val : ι → ℤ) (L : List (FRow ι × ℤ))
    (hval : ∀ p ∈ U, 0 ≤ val p)
    (hrows : ∀ e ∈ L, e.1.bound ≤ (U.map fun p => e.1.coeff p * val p).sum)
    (h : Farkas.check U L = true) : False := by
  simp only [Farkas.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hmul, hc⟩, hb⟩ := h
  have h1 := Farkas.bounds_le_value U val L hrows hmul
  have h2 := Farkas.value_nonpos U val L hval hc
  omega

end Erdos151
