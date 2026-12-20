import MathProofs.Erdos151.RamseyClassMatch

/-! The coefficients of the kinds at pairs of positions given by their values.
The kernel unfolds a numeral of `Fin n` and a membership of `Fin n` in a list
before it can compare them, which costs more than ten times the comparison of
natural numbers. `Kind.coeffN` is `Kind.coeff` at the values of the positions
(`Kind.coeffN_eq`), and a leaf whose chunks pass with the coefficients by value
passes (`Leaf.check_ofN`). The bounds and the other conditions are unchanged. -/
open Finset

namespace Erdos151

/-- The values of a pair of positions determine the pair. -/
theorem Fin.pair_val_eq_iff {n : ℕ} (p : Fin n × Fin n) (x y : Fin n) :
    (p.1.val, p.2.val) = ((x : ℕ), (y : ℕ)) ↔ p = (x, y) := by
  simp [Prod.ext_iff, Fin.val_eq_val]

/-- A position of a list, by its value. -/
def Kind.hasN (T : List (Fin n)) (a : ℕ) : Bool := decide (a ∈ T.map Fin.val)

theorem Kind.hasN_eq (T : List (Fin n)) (x : Fin n) : Kind.hasN T x.val = T.contains x := by
  induction T with
  | nil => rfl
  | cons y T ih =>
      simp only [Kind.hasN, List.map_cons, List.mem_cons, List.contains_cons] at ih ⊢
      by_cases h : x = y
      · subst h
        simp
      · have hv : x.val ≠ y.val := fun e => h ((Fin.val_inj).mp e)
        have hb : (x == y) = false := by simp [h]
        have hd : decide (x.val = y.val ∨ x.val ∈ List.map Fin.val T) =
            decide (x.val ∈ List.map Fin.val T) := by simp [hv]
        rw [hb, Bool.false_or, hd, ih]

/-- The indicator of the two orders of a pair of positions, by the values. -/
def pairCoeffN (i j : Fin n) (a b : ℕ) : ℤ :=
  if (a, b) = ((i : ℕ), (j : ℕ)) ∨ (a, b) = ((j : ℕ), (i : ℕ)) then 1 else 0

theorem pairCoeffN_eq (i j : Fin n) (p : Fin n × Fin n) :
    pairCoeffN i j p.1.val p.2.val = if p = (i, j) ∨ p = (j, i) then 1 else 0 := by
  simp only [pairCoeffN, Fin.pair_val_eq_iff]

theorem pairCoeff_eq_pairCoeffN (i j : Fin n) (p : Fin n × Fin n) :
    pairCoeff i j p = pairCoeffN i j p.1.val p.2.val := by
  rw [pairCoeffN_eq]
  unfold pairCoeff
  split
  · next h => subst h; simp
  · rfl

/-- The coefficient of a kind at a pair of positions, by the values of the positions. -/
def Kind.coeffN : Kind n → ℕ → ℕ → ℤ
  | .total, _, _ => 1
  | .cap i, a, b => -((if a = (i : ℕ) then 1 else 0) + (if b = (i : ℕ) then 1 else 0))
  | .paircap i j, a, b => -pairCoeffN i j a b
  | .floor _K T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .innerFloor _K T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .impossibleInnerFloor _ _, _, _ => 0
  | .contact x y, a, b => pairCoeffN x y a b
  | .pair i j _, a, b => pairCoeffN i j a b
  | .nosilent x y _ _, a, b => pairCoeffN x y a b
  | .sees i _ R, a, b =>
      (if a = (i : ℕ) && Kind.hasN R b then 1 else 0) + (if b = (i : ℕ) && Kind.hasN R a then 1 else 0)
  | .hit x y, a, b => pairCoeffN x y a b
  | .silent _ _ T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .impossibleFloor _ _, _, _ => 0
  | .impossibleSilent _ _ _, _, _ => 0
  | .le i j _, a, b => -pairCoeffN i j a b
  | .ge i j _, a, b => pairCoeffN i j a b

/-- The coefficients by value are the coefficients. -/
theorem Kind.coeffN_eq (k : Kind n) (p : Fin n × Fin n) : k.coeffN p.1.val p.2.val = k.coeff p := by
  cases k with
  | total => rfl
  | cap i => simp only [Kind.coeffN, Kind.coeff, Fin.val_eq_val]
  | paircap i j => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | floor K T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | innerFloor K T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | impossibleInnerFloor K T => rfl
  | contact x y => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | pair i j d => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | nosilent x y i j => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | sees i a R =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true, Fin.val_eq_val, decide_eq_true_eq]
      simp only [Kind.hasN_eq]
  | hit x y => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | silent x y T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | impossibleFloor K T => rfl
  | impossibleSilent x y T => rfl
  | le i j k => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | ge i j k => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]

/-- The row of a row, with the coefficients by value. -/
def Row.rowN (cfg : Config) : Row cfg.n → FRow (ℕ × ℕ)
  | .pos k => ⟨fun q => k.coeffN q.1 q.2, k.bound cfg⟩
  | .neg k => ⟨fun q => -k.coeffN q.1 q.2, -(k.bound cfg)⟩

/-- The rows of one leaf with their multipliers, with the coefficients by value. -/
def Leaf.rowsN (cfg : Config) (entries : List (Row cfg.n × ℤ)) :
    List (FRow (ℕ × ℕ) × ℤ) :=
  entries.map fun e => (e.1.rowN cfg, e.2)

/-- The coefficient of a row by value is the coefficient of the row. -/
theorem Row.coeff_rowN (cfg : Config) (r : Row cfg.n) (p : Fin cfg.n × Fin cfg.n) :
    (r.rowN cfg).coeff (p.1.val, p.2.val) = (r.row cfg).coeff p := by
  cases r with
  | pos k => exact Kind.coeffN_eq k p
  | neg k =>
      show -k.coeffN p.1.val p.2.val = -k.coeff p
      rw [Kind.coeffN_eq]

/-- The combined coefficient at a pair of positions, by value, is the combined
coefficient. -/
theorem Leaf.combinedAt_N (cfg : Config) (entries : List (Row cfg.n × ℤ)) (p : Fin cfg.n × Fin cfg.n) :
    Farkas.combinedAt (p.1.val, p.2.val) (Leaf.rowsN cfg entries) =
      Farkas.combinedAt p (Leaf.rows cfg entries) := by
  induction entries generalizing p with
  | nil => rfl
  | cons e t ih =>
      simp only [Leaf.rowsN, Leaf.rows, Farkas.combinedAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, Row.coeff_rowN]

/-- The multipliers give a nonpositive combined coefficient at every unknown of
one chunk, by the values of the positions. -/
def Leaf.unkPartN (cfg : Config) (entries : List (Row cfg.n × ℤ))
    (chunk : List (Fin cfg.n × Fin cfg.n)) : Bool :=
  chunk.all fun p => Farkas.combinedAt (p.1.val, p.2.val) (Leaf.rowsN cfg entries) ≤ 0

theorem Leaf.unkPart_of_N {cfg : Config} {entries : List (Row cfg.n × ℤ)}
    {chunk : List (Fin cfg.n × Fin cfg.n)} (h : Leaf.unkPartN cfg entries chunk = true) :
    Leaf.unkPart cfg entries chunk = true := by
  simp only [Leaf.unkPartN, Leaf.unkPart, List.all_eq_true] at h ⊢
  intro p hp
  have h1 := h p hp
  rw [Leaf.combinedAt_N] at h1
  exact h1

/-- Check one leaf. The entries are given by `ok`, the unknowns in chunks by
the coefficients at the values of the positions, and the remaining conditions
by `hr`. -/
theorem Leaf.check_ofN {cfg : Config} {entries ok : List (Row cfg.n × ℤ)}
    {chunks : List (List (Fin cfg.n × Fin cfg.n))} {path : List (Row cfg.n)}
    (hok : Leaf.okPart cfg path ok = true) (he : ok = entries)
    (hU : cfg.unknownList = chunks.flatMap id)
    (hc : ∀ c ∈ chunks, Leaf.unkPartN cfg entries c = true)
    (hr : Leaf.restPart cfg entries = true) : Leaf.check cfg path entries = true := by
  refine Leaf.check_of hok he hU ?_ hr
  intro c hc'
  exact Leaf.unkPart_of_N (hc c hc')

end Erdos151
