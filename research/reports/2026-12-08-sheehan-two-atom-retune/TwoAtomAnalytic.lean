import Mathlib

/-!
# Two-atom barrier: the incompatibility inequality

This file holds Table 1 of `paper.tex` as two lists of polynomials and the
real inequality of Section 6 that makes the two atom inequalities
incompatible. For each target parity `t` and all real `0 < 2β ≤ α < 1`,

  `α ^ 15 < P₀⁽ᵗ⁾(α, β) * (1 - β / (1 + 15 α ^ 15)) ^ 15`     (`key`).

* For `α ≤ 15/16` the proof is a dyadic box certificate with denominator
  `2 ^ 14`. The kernel decides it (`boxCheck`, by `decide +kernel`), and
  `boxCheck_sound` turns the result into the real inequality. The certificate
  follows `checkBoxes` in `two-atom-certificate.cjs`: same start box, same
  longer-side split rule, same corner test.
* For `α ≥ 15/16` the proof uses `P₀ ≥ 1 + 45 α¹⁴β ≥ (1 + β/4)¹⁵` and
  `(1 + β/4)(1 - β/(1 + 15α¹⁵)) ≥ 1` (`key_high`).

This file does not depend on the graph. The connection to `Λ₁` is made in
`TwoAtomCert.lean`, where the kernel checks that the certified atoms have
exactly the counts recorded here.
-/

namespace TwoAtom

/-! ## Table 1 -/

/-- A row of Table 1: an entry `((i, k), N)` stands for the monomial `N α^i β^k`. -/
abbrev Row := List ((ℕ × ℕ) × ℕ)

/-- `Λ₁(z) = N₁₄,₁ α¹⁴β + Σ_{k=8}^{11} N₀,ₖ βᵏ`, one row of Table 1. -/
def tableRow (n14 n8 n9 n10 n11 : ℕ) : Row :=
  [((14, 1), n14), ((0, 8), n8), ((0, 9), n9), ((0, 10), n10), ((0, 11), n11)]

/-- Table 1 for target parity `t = 1`; local labels `1, 3, 5, 9, 11, …, 31`. -/
def oddRows : List Row :=
  [tableRow 30 0 0 0 0, tableRow 15 8 216 370 35, tableRow 0 64 453 304 5,
   tableRow 0 58 366 285 24, tableRow 0 34 427 394 8, tableRow 0 54 357 356 29,
   tableRow 0 44 425 299 15, tableRow 0 52 379 355 9, tableRow 0 52 409 277 20,
   tableRow 0 52 402 303 8, tableRow 0 58 401 278 8, tableRow 0 54 412 252 11,
   tableRow 0 62 407 262 3, tableRow 0 58 411 225 5, tableRow 0 64 417 226 2]

/-- Table 1 for target parity `t = 0`; local labels `2, 4, …, 30`. -/
def evenRows : List Row :=
  [tableRow 30 0 0 0 0, tableRow 15 8 216 370 35, tableRow 0 64 453 304 5,
   tableRow 0 22 377 514 38, tableRow 0 58 366 285 24, tableRow 0 34 427 394 8,
   tableRow 0 54 357 356 29, tableRow 0 44 425 299 15, tableRow 0 52 379 355 9,
   tableRow 0 52 409 277 20, tableRow 0 52 402 303 8, tableRow 0 58 401 278 8,
   tableRow 0 54 412 252 11, tableRow 0 62 407 262 3, tableRow 0 58 411 225 5]

/-- The rows of Table 1 for target parity `t`. -/
def rowsOf (t : ℕ) : List Row := if t % 2 = 1 then oddRows else evenRows

/-- The value of a row at `(a, b)`. -/
def rowEval (r : Row) (a b : ℝ) : ℝ := (r.map fun e => (e.2 : ℝ) * (a ^ e.1.1 * b ^ e.1.2)).sum

/-- `P₀(a, b) = ∏_z (1 + Λ₁(z))`, with `Λ₁(z)` given by the rows. -/
def P0 (rows : List Row) (a b : ℝ) : ℝ := (rows.map fun r => 1 + rowEval r a b).prod

theorem rowsOf_length (t : ℕ) : (rowsOf t).length = 15 := by
  unfold rowsOf; split_ifs <;> rfl

theorem rowsOf_deg (t : ℕ) : ∀ r ∈ rowsOf t, ∀ e ∈ r, e.1.1 + e.1.2 ≤ 15 := by
  unfold rowsOf; split_ifs <;> decide

/-! ## Elementary properties of `P₀` -/

section Elementary

variable {a b a' b' : ℝ}

theorem rowEval_nonneg (r : Row) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ rowEval r a b := by
  unfold rowEval
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (by positivity) ih

theorem rowEval_mono (r : Row) (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hbb : b ≤ b') :
    rowEval r a b ≤ rowEval r a' b' := by
  unfold rowEval
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    exact mul_le_mul (pow_le_pow_left₀ ha haa _) (pow_le_pow_left₀ hb hbb _) (by positivity)
      (pow_nonneg (ha.trans haa) _)

/-- A single term of a row is at most the row. -/
theorem term_le_rowEval {r : Row} {e : (ℕ × ℕ) × ℕ} (he : e ∈ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (e.2 : ℝ) * (a ^ e.1.1 * b ^ e.1.2) ≤ rowEval r a b := by
  unfold rowEval
  induction r with
  | nil => simp at he
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have := rowEval_nonneg r ha hb
      unfold rowEval at this
      linarith
    · have := ih he
      have hx : 0 ≤ (x.2 : ℝ) * (a ^ x.1.1 * b ^ x.1.2) := by positivity
      linarith

theorem one_le_P0 (rows : List Row) (ha : 0 ≤ a) (hb : 0 ≤ b) : 1 ≤ P0 rows a b := by
  unfold P0
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.prod_cons]
    have := rowEval_nonneg r ha hb
    nlinarith

theorem P0_mono (rows : List Row) (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hbb : b ≤ b') :
    P0 rows a b ≤ P0 rows a' b' := by
  have h1 := one_le_P0 rows ha hb
  unfold P0 at *
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons, List.prod_cons] at h1 ⊢
    have hr := rowEval_nonneg r ha hb
    have hrest := one_le_P0 rows ha hb
    unfold P0 at hrest
    exact mul_le_mul (by linarith [rowEval_mono r ha haa hb hbb]) (ih hrest) (by linarith)
      (by linarith [rowEval_nonneg r (ha.trans haa) (hb.trans hbb)])

/-- `∏ (1 + xᵢ) ≥ 1 + Σ xᵢ` for nonnegative `xᵢ`. -/
theorem one_add_sum_le_P0 (rows : List Row) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + (rows.map fun r => rowEval r a b).sum ≤ P0 rows a b := by
  induction rows with
  | nil => simp [P0]
  | cons r rows ih =>
    simp only [P0, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    have hr := rowEval_nonneg r ha hb
    have hs : 0 ≤ (rows.map fun r => rowEval r a b).sum :=
      List.sum_nonneg (by simpa using fun r _ => rowEval_nonneg r ha hb)
    nlinarith

/-- The `α¹⁴β` coefficients of the first two rows sum to `45` for both parities. -/
theorem P0_ge_linear (t : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + 45 * (a ^ 14 * b) ≤ P0 (rowsOf t) a b := by
  obtain ⟨r0, r1, rest, hrows, h0, h1⟩ : ∃ r0 r1 rest, rowsOf t = r0 :: r1 :: rest ∧
      ((14, 1), 30) ∈ r0 ∧ ((14, 1), 15) ∈ r1 := by
    unfold rowsOf; split_ifs
    · exact ⟨_, _, _, rfl, by decide, by decide⟩
    · exact ⟨_, _, _, rfl, by decide, by decide⟩
  have key := one_add_sum_le_P0 (rowsOf t) ha hb
  rw [hrows] at key ⊢
  simp only [List.map_cons, List.sum_cons] at key
  have e0 := term_le_rowEval h0 ha hb
  have e1 := term_le_rowEval h1 ha hb
  have hs : 0 ≤ (rest.map fun r => rowEval r a b).sum :=
    List.sum_nonneg (by simpa using fun r _ => rowEval_nonneg r ha hb)
  simp only [pow_one, Nat.cast_ofNat] at e0 e1
  linarith

end Elementary

/-! ## The box certificate for `α ≤ 15/16` -/

/-- The common denominator `2 ^ 14` of the box corners. -/
def Dn : ℕ := 16384

/-- `Dn ^ 15 * (1 + Λ₁)` at the corner `(A / Dn, B / Dn)`, as an integer. -/
def rowInt (r : Row) (A B : ℕ) : ℕ :=
  Dn ^ 15 + (r.map fun e => e.2 * A ^ e.1.1 * B ^ e.1.2 * Dn ^ (15 - e.1.1 - e.1.2)).sum

/-- `Dn ^ 225 * P₀` at the corner `(A / Dn, B / Dn)`, as an integer. -/
def P0Int (rows : List Row) (A B : ℕ) : ℕ := (rows.map fun r => rowInt r A B).prod

/-- The corner test on `[al, au] × [bl, bu] / Dn`, as in `checkBoxes`. Put
`s₀ = 1 + 15 (al/Dn)¹⁵` and `u = min(bu, au/2)/Dn`, which bounds `β` in the
box and on the region `2β ≤ α`. The test is `u < s₀` and
`(au/Dn)¹⁵ < P₀(al/Dn, bl/Dn) (1 - u/s₀)¹⁵`, multiplied out to integers with
`S = Dn¹⁵ s₀` and `U = 2 Dn u`. -/
def leafOK (rows : List Row) (al au bl bu : ℕ) : Bool :=
  let S := Dn ^ 15 + 15 * al ^ 15
  let U := min (2 * bu) au
  U * Dn ^ 15 < 2 * Dn * S &&
    au ^ 15 * Dn ^ 210 * (2 * Dn * S) ^ 15 < P0Int rows al bl * (2 * Dn * S - U * Dn ^ 15) ^ 15

/-- Recursive box test with the split rule of `checkBoxes`: discard a box that
misses `2β ≤ α`, accept a box whose corner test passes, and otherwise halve
the longer side. -/
def boxCheck (rows : List Row) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, al, au, bl, bu =>
    au < 2 * bl || leafOK rows al au bl bu ||
      (if bu - bl ≤ au - al then
        boxCheck rows fuel al ((al + au) / 2) bl bu && boxCheck rows fuel ((al + au) / 2) au bl bu
      else
        boxCheck rows fuel al au bl ((bl + bu) / 2) && boxCheck rows fuel al au ((bl + bu) / 2) bu)

theorem Dn_pos : (0 : ℝ) < Dn := by norm_num [Dn]

theorem rowInt_cast (r : Row) (hr : ∀ e ∈ r, e.1.1 + e.1.2 ≤ 15) (A B : ℕ) :
    (rowInt r A B : ℝ) = (Dn : ℝ) ^ 15 * (1 + rowEval r ((A : ℝ) / Dn) ((B : ℝ) / Dn)) := by
  have hD := Dn_pos
  unfold rowInt rowEval
  push_cast
  rw [mul_add, mul_one]
  congr 1
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))]
    congr 1
    have he := hr e (List.mem_cons_self ..)
    have hpow : (Dn : ℝ) ^ 15 = (Dn : ℝ) ^ (15 - e.1.1 - e.1.2) * (Dn : ℝ) ^ e.1.1 * (Dn : ℝ) ^ e.1.2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow, div_pow, div_pow]
    field_simp
    push_cast
    ring

theorem P0Int_cast (rows : List Row) (hr : ∀ r ∈ rows, ∀ e ∈ r, e.1.1 + e.1.2 ≤ 15) (A B : ℕ) :
    (P0Int rows A B : ℝ) = (Dn : ℝ) ^ (15 * rows.length) * P0 rows ((A : ℝ) / Dn) ((B : ℝ) / Dn) := by
  induction rows with
  | nil => simp [P0Int, P0]
  | cons r rows ih =>
    simp only [P0Int, P0, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    rw [Nat.cast_mul, rowInt_cast r (hr r (List.mem_cons_self ..)),
      ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))]
    ring

/-- Soundness of one corner test. -/
theorem leafOK_sound (rows : List Row) (hr : ∀ r ∈ rows, ∀ e ∈ r, e.1.1 + e.1.2 ≤ 15)
    (hlen : rows.length = 15) {al au bl bu : ℕ} (h : leafOK rows al au bl bu = true) {α β : ℝ}
    (ha0 : (al : ℝ) / Dn ≤ α) (ha1 : α ≤ (au : ℝ) / Dn) (hb0 : (bl : ℝ) / Dn ≤ β)
    (hb1 : β ≤ (bu : ℝ) / Dn) (hab : 2 * β ≤ α) :
    α ^ 15 < P0 rows α β * (1 - β / (1 + 15 * α ^ 15)) ^ 15 := by
  unfold leafOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hle : min (2 * bu) au * Dn ^ 15 ≤ 2 * Dn * (Dn ^ 15 + 15 * al ^ 15) := h1.le
  -- the two integer inequalities over the reals
  have h1r : ((min (2 * bu) au : ℕ) : ℝ) * (Dn : ℝ) ^ 15 <
      2 * Dn * ((Dn : ℝ) ^ 15 + 15 * (al : ℝ) ^ 15) := by
    exact_mod_cast h1
  have h2r : (au : ℝ) ^ 15 * (Dn : ℝ) ^ 210 * (2 * Dn * ((Dn : ℝ) ^ 15 + 15 * (al : ℝ) ^ 15)) ^ 15 <
      (P0Int rows al bl : ℝ) * (2 * Dn * ((Dn : ℝ) ^ 15 + 15 * (al : ℝ) ^ 15) -
        ((min (2 * bu) au : ℕ) : ℝ) * (Dn : ℝ) ^ 15) ^ 15 := by
    have hcast : ((2 * Dn * (Dn ^ 15 + 15 * al ^ 15) - min (2 * bu) au * Dn ^ 15 : ℕ) : ℝ) =
        2 * Dn * ((Dn : ℝ) ^ 15 + 15 * (al : ℝ) ^ 15) - ((min (2 * bu) au : ℕ) : ℝ) * (Dn : ℝ) ^ 15 := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [← hcast]
    exact_mod_cast h2
  rw [P0Int_cast rows hr, hlen] at h2r
  have hD : (0 : ℝ) < Dn := Dn_pos
  have hβU : β * (2 * Dn) ≤ ((min (2 * bu) au : ℕ) : ℝ) := by
    push_cast
    refine le_min ?_ ?_
    · have := (le_div_iff₀ hD).mp hb1; linarith
    · have := (le_div_iff₀ hD).mp ha1
      have := mul_le_mul_of_nonneg_right hab hD.le
      linarith
  -- abbreviations
  set D : ℝ := (Dn : ℝ) with hDdef
  set U : ℝ := ((min (2 * bu) au : ℕ) : ℝ) with hU
  set a0 : ℝ := (al : ℝ) / D with ha0def
  set b0 : ℝ := (bl : ℝ) / D with hb0def
  set S : ℝ := D ^ 15 + 15 * (al : ℝ) ^ 15 with hSdef
  have ha0n : 0 ≤ a0 := by positivity
  have hb0n : 0 ≤ b0 := by positivity
  have hαn : 0 ≤ α := ha0n.trans ha0
  have hβn : 0 ≤ β := hb0n.trans hb0
  have hSpos : 0 < S := by positivity
  have hs0 : S = D ^ 15 * (1 + 15 * a0 ^ 15) := by
    rw [hSdef, ha0def, div_pow]; field_simp
  set c : ℝ := 2 * D * S - U * D ^ 15 with hc
  have hcpos : 0 < c := by linarith
  -- `β / s ≤ U D¹⁵ / (2 D S) = 1 - c / (2 D S)`
  set s : ℝ := 1 + 15 * α ^ 15 with hs
  have hss0 : 1 + 15 * a0 ^ 15 ≤ s := by
    have := pow_le_pow_left₀ ha0n ha0 15
    linarith
  have hs0pos : 0 < 1 + 15 * a0 ^ 15 := by positivity
  have hβs : β / s ≤ 1 - c / (2 * D * S) := by
    have e : 1 - c / (2 * D * S) = U / (2 * D) / (1 + 15 * a0 ^ 15) := by
      rw [hc, hs0]; field_simp; ring
    rw [e]
    calc β / s ≤ β / (1 + 15 * a0 ^ 15) := div_le_div_of_nonneg_left hβn hs0pos hss0
      _ ≤ U / (2 * D) / (1 + 15 * a0 ^ 15) := by
          apply div_le_div_of_nonneg_right _ hs0pos.le
          rw [le_div_iff₀ (by positivity)]; exact hβU
  have hkpos : 0 ≤ c / (2 * D * S) := by positivity
  have hfac : c / (2 * D * S) ≤ 1 - β / s := by linarith
  -- the corner value
  have hcorner : ((au : ℝ) / D) ^ 15 < P0 rows a0 b0 * (c / (2 * D * S)) ^ 15 := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3 : ((au : ℝ) ^ 15 * (2 * D * S) ^ 15) * D ^ 210 <
        (P0 rows a0 b0 * c ^ 15 * D ^ 15) * D ^ 210 := by
      have e1 : ((au : ℝ) ^ 15 * (2 * D * S) ^ 15) * D ^ 210 =
          (au : ℝ) ^ 15 * D ^ 210 * (2 * D * S) ^ 15 := by ring
      have e2 : (P0 rows a0 b0 * c ^ 15 * D ^ 15) * D ^ 210 =
          D ^ (15 * 15) * P0 rows a0 b0 * c ^ 15 := by ring
      rw [e1, e2]; exact h2r
    exact lt_of_mul_lt_mul_right h3 (by positivity)
  have hP := P0_mono rows ha0n ha0 hb0n hb0
  calc α ^ 15 ≤ ((au : ℝ) / D) ^ 15 := pow_le_pow_left₀ hαn ha1 15
    _ < P0 rows a0 b0 * (c / (2 * D * S)) ^ 15 := hcorner
    _ ≤ P0 rows α β * (1 - β / s) ^ 15 :=
        mul_le_mul hP (pow_le_pow_left₀ hkpos hfac 15) (by positivity)
          (le_trans zero_le_one (one_le_P0 rows hαn hβn))

/-- Soundness of the recursive box test. -/
theorem boxCheck_sound (rows : List Row) (hr : ∀ r ∈ rows, ∀ e ∈ r, e.1.1 + e.1.2 ≤ 15)
    (hlen : rows.length = 15) (fuel : ℕ) :
    ∀ al au bl bu : ℕ, boxCheck rows fuel al au bl bu = true → ∀ α β : ℝ,
      (al : ℝ) / Dn ≤ α → α ≤ (au : ℝ) / Dn → (bl : ℝ) / Dn ≤ β → β ≤ (bu : ℝ) / Dn →
      2 * β ≤ α → α ^ 15 < P0 rows α β * (1 - β / (1 + 15 * α ^ 15)) ^ 15 := by
  induction fuel with
  | zero => intro al au bl bu h; simp [boxCheck] at h
  | succ n ih =>
    intro al au bl bu h α β ha0 ha1 hb0 hb1 hab
    simp only [boxCheck, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · -- the box misses the region `2β ≤ α`
      exfalso
      have hD : (0 : ℝ) < Dn := Dn_pos
      have hlt : (au : ℝ) < 2 * bl := by exact_mod_cast h
      have e0 := (div_le_iff₀ hD).mp hb0
      have e1 := (le_div_iff₀ hD).mp ha1
      have := mul_le_mul_of_nonneg_right hab hD.le
      nlinarith
    · exact leafOK_sound rows hr hlen h ha0 ha1 hb0 hb1 hab
    · split_ifs at h
      · rw [Bool.and_eq_true] at h
        rcases le_total α ((((al + au) / 2 : ℕ) : ℝ) / Dn) with hm | hm
        · exact ih _ _ _ _ h.1 α β ha0 hm hb0 hb1 hab
        · exact ih _ _ _ _ h.2 α β hm ha1 hb0 hb1 hab
      · rw [Bool.and_eq_true] at h
        rcases le_total β ((((bl + bu) / 2 : ℕ) : ℝ) / Dn) with hm | hm
        · exact ih _ _ _ _ h.1 α β ha0 ha1 hb0 hm hab
        · exact ih _ _ _ _ h.2 α β ha0 ha1 hm hb1 hab

/-! ## The region `α ≥ 15/16` -/

/-- For `α ≥ 15/16`: `P₀ ≥ 1 + 45 α¹⁴β ≥ (1 + β/4)¹⁵`, and
`(1 + β/4)(1 - β/(1 + 15α¹⁵)) ≥ 1 > α`. -/
theorem key_high (rows : List Row)
    (hP : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 + 45 * (a ^ 14 * b) ≤ P0 rows a b)
    {α β : ℝ} (hα0 : 15 / 16 ≤ α) (hα1 : α < 1) (hβ : 0 < β) (hab : 2 * β ≤ α) :
    α ^ 15 < P0 rows α β * (1 - β / (1 + 15 * α ^ 15)) ^ 15 := by
  have hα : 0 ≤ α := by linarith
  set s : ℝ := 1 + 15 * α ^ 15 with hs
  have hs48 : 24 / 5 ≤ s := by
    have h1 : (15 / 16 : ℝ) ^ 15 ≤ α ^ 15 := pow_le_pow_left₀ (by norm_num) hα0 15
    have h2 : (24 / 5 : ℝ) ≤ 1 + 15 * (15 / 16) ^ 15 := by norm_num
    linarith
  have hspos : 0 < s := by linarith
  -- convexity of `x ↦ x¹⁵` on `[1, 9/8]`
  have hgeo : (1 + β / 4) ^ 15 ≤ 1 + 8 * (β / 4) * ((9 / 8) ^ 15 - 1) := by
    have hc := (convexOn_pow (𝕜 := ℝ) 15).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show (9 / 8 : ℝ) ∈ Set.Ici 0 by norm_num) (show (0 : ℝ) ≤ 1 - 8 * (β / 4) by linarith)
      (show (0 : ℝ) ≤ 8 * (β / 4) by linarith) (show 1 - 8 * (β / 4) + 8 * (β / 4) = (1 : ℝ) by ring)
    simp only [smul_eq_mul, one_pow, mul_one] at hc
    have e : 1 - 8 * (β / 4) + 8 * (β / 4) * (9 / 8) = 1 + β / 4 := by ring
    rw [e] at hc
    linarith
  have hlin : 1 + 8 * (β / 4) * ((9 / 8) ^ 15 - 1) ≤ 1 + 45 * (α ^ 14 * β) := by
    have h1 : (15 / 16 : ℝ) ^ 14 ≤ α ^ 14 := pow_le_pow_left₀ (by norm_num) hα0 14
    have h2 : 2 * ((9 / 8 : ℝ) ^ 15 - 1) ≤ 45 * (15 / 16) ^ 14 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 45 * β)
    nlinarith
  have hP' := hP α β hα hβ.le
  have hprod : 1 ≤ (1 + β / 4) * (1 - β / s) := by
    have e : (1 + β / 4) * (1 - β / s) - 1 = β / 4 * (s - 4 - β) / s := by
      field_simp; ring
    have : 0 ≤ β / 4 * (s - 4 - β) / s := by
      apply div_nonneg _ hspos.le
      apply mul_nonneg (by linarith) (by linarith)
    linarith
  have hk : 0 ≤ 1 - β / s := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  calc α ^ 15 < 1 := pow_lt_one₀ hα hα1 (by norm_num)
    _ ≤ ((1 + β / 4) * (1 - β / s)) ^ 15 := one_le_pow₀ hprod
    _ = (1 + β / 4) ^ 15 * (1 - β / s) ^ 15 := mul_pow _ _ _
    _ ≤ P0 rows α β * (1 - β / s) ^ 15 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk 15)

/-! ## The incompatibility inequality -/

theorem box_odd : boxCheck oddRows 40 0 15360 0 8192 = true := by decide +kernel

theorem box_even : boxCheck evenRows 40 0 15360 0 8192 = true := by decide +kernel

/-- Paper, Proposition 4, in root-free form: for both target parities and all
real `0 < 2β ≤ α < 1`, `α¹⁵ < P₀⁽ᵗ⁾(α, β) (1 - β/(1 + 15α¹⁵))¹⁵`. -/
theorem key (t : ℕ) {α β : ℝ} (hβ : 0 < β) (hab : 2 * β ≤ α) (hα : α < 1) :
    α ^ 15 < P0 (rowsOf t) α β * (1 - β / (1 + 15 * α ^ 15)) ^ 15 := by
  rcases le_or_gt α (15 / 16) with h | h
  · have hbox : boxCheck (rowsOf t) 40 0 15360 0 8192 = true := by
      unfold rowsOf; split_ifs
      · exact box_odd
      · exact box_even
    refine boxCheck_sound _ (rowsOf_deg t) (rowsOf_length t) 40 0 15360 0 8192 hbox α β ?_ ?_ ?_ ?_ hab
    · simp only [Nat.cast_zero, zero_div]; linarith
    · norm_num [Dn]; linarith
    · simp only [Nat.cast_zero, zero_div]; linarith
    · norm_num [Dn]; linarith
  · exact key_high _ (fun a b ha hb => P0_ge_linear t ha hb) h.le hα hβ hab

end TwoAtom
