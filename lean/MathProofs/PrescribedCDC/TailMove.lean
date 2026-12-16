import MathProofs.PrescribedCDC.TailBounds

/-!
# Moving packed witnesses and reading the cover

Witness fields sit side by side, 352 bits apart. A relabelling moves the
256 point bits of every field by its two component maps, and the 96
bound bits by its mask map. A covered slot has a live witness whose
moved field matches the product there, without excess. Nothing here
depends on the certificate.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail

set_option exponentiation.threshold 10000

/-! ## Masks at a stride of 352 -/

theorem one_testBit' (i : ℕ) : (1 : ℕ).testBit i = decide (i = 0) := by
  cases i with
  | zero => rfl
  | succ i => simp [Nat.testBit_succ]

theorem stripe_testBit (n x : ℕ) : (stripe n).testBit x = decide (x < 352 * n ∧ x % 352 = 0) := by
  unfold stripe
  rw [geom_eq (by decide), ← Nat.one_mul (geomR 352 n), rep_testBit (by norm_num), one_testBit']
  by_cases h : x < 352 * n
  · rw [decide_eq_true h, Bool.true_and]
    exact decide_eq_decide.mpr (by simp [h])
  · rw [decide_eq_false h, Bool.false_and]
    exact (decide_eq_false (by omega)).symm

theorem low_ones_testBit (w r : ℕ) : (2 ^ w - 1).testBit r = decide (r < w) :=
  Nat.testBit_two_pow_sub_one w r

theorem stripe_mul_testBit {n w x : ℕ} (hw : w ≤ 352) :
    (stripe n * (2 ^ w - 1)).testBit x = decide (x < 352 * n ∧ x % 352 < w) := by
  unfold stripe
  rw [geom_eq (by decide), Nat.mul_comm, rep_testBit (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w)
    (by decide)) (Nat.pow_le_pow_right (by decide) hw)), low_ones_testBit]
  by_cases h : x < 352 * n
  · rw [decide_eq_true h, Bool.true_and]
    exact decide_eq_decide.mpr (by simp [h])
  · rw [decide_eq_false h, Bool.false_and]
    exact (decide_eq_false (by omega)).symm

theorem lowBits_testBit (r : ℕ) : lowBits.testBit r = decide (r < 256 ∧ r % 16 = 0) := by
  unfold lowBits
  rw [geom_eq (by decide), ← Nat.one_mul (geomR 16 16), rep_testBit (by norm_num), one_testBit']
  by_cases h : r < 256
  · rw [decide_eq_true (show r < 16 * 16 by omega), Bool.true_and]
    exact decide_eq_decide.mpr (by simp [h])
  · rw [decide_eq_false (show ¬r < 16 * 16 by omega), Bool.false_and]
    exact (decide_eq_false (by omega)).symm

theorem lowBits_lt : lowBits < 2 ^ 352 := by
  apply Nat.lt_pow_two_of_testBit
  intro r hr
  rw [lowBits_testBit]
  exact decide_eq_false (by omega)

theorem stripe_lowBits_testBit (n x : ℕ) :
    (stripe n * lowBits).testBit x = decide (x < 352 * n ∧ x % 352 < 256 ∧ x % 352 % 16 = 0) := by
  unfold stripe
  rw [geom_eq (by decide), Nat.mul_comm, rep_testBit lowBits_lt, lowBits_testBit]
  by_cases h : x < 352 * n
  · rw [decide_eq_true h, Bool.true_and]
    exact decide_eq_decide.mpr (by simp [h])
  · rw [decide_eq_false h, Bool.false_and]
    exact (decide_eq_false (by omega)).symm

/-! ## Gathering pieces -/

theorem gather_cons (N S base step c : ℕ) (cs : List ℕ) (p : ℕ) :
    gather N S base step (c :: cs) p =
      ((N >>> (base + step * c)) &&& S) <<< p ||| gather N S base step cs (p + step) := rfl

theorem gather_testBit (N S base step : ℕ) : ∀ (cs : List ℕ) (p x : ℕ),
    (gather N S base step cs p).testBit x = true ↔ ∃ i < cs.length, p + step * i ≤ x ∧
      S.testBit (x - (p + step * i)) = true ∧
      N.testBit (base + step * cs.getD i 0 + (x - (p + step * i))) = true
  | [], p, x => by simp [gather]
  | c :: cs, p, x => by
    rw [gather_cons, Nat.testBit_or, Bool.or_eq_true, gather_testBit N S base step cs, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
      · refine ⟨0, by simp, by omega, ?_, ?_⟩
        · simpa using h3
        · simpa [Nat.add_comm] using h2
      · refine ⟨i + 1, by simp; omega, by rw [Nat.mul_succ]; omega, ?_, ?_⟩
        · rwa [show p + step * (i+1) = p + step + step * i by ring]
        · rwa [show p + step * (i+1) = p + step + step * i by ring, List.getD_cons_succ]
    · rintro ⟨i, hi, h1, h2, h3⟩
      cases i with
      | zero =>
        left
        simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at h1 h2 h3
        exact ⟨h1, h3, h2⟩
      | succ i =>
        right
        refine ⟨i, by simpa using hi, by rw [Nat.mul_succ] at h1; omega, ?_, ?_⟩
        · rwa [show p + step * (i+1) = p + step + step * i by ring] at h2
        · rwa [show p + step * (i+1) = p + step + step * i by ring, List.getD_cons_succ] at h3

/-! ## Moving one field -/

/-- What a relabelling must satisfy for its fields to move correctly. -/
structure Lane.Sized (L : Lane) : Prop where
  c0_len : L.c0s.length = 16
  c1_len : L.c1s.length = 16
  mu_len : L.mus.length = 32
  c0_lt : ∀ u < 16, L.c0s.getD u 0 < 16
  c1_lt : ∀ v < 16, L.c1s.getD v 0 < 16
  mu_lt : ∀ m < 32, L.mus.getD m 0 < 32

theorem gather_points {L : Lane} (hL : L.Sized) {n N k u j : ℕ} (hk : k < n) (hu : u < 16)
    (hj : j < 16) :
    (gather N (stripe n * 65535) 0 16 L.c0s 0).testBit (352*k + 16*u + j) =
      N.testBit (352*k + 16 * L.c0s.getD u 0 + j) := by
  have hS : stripe n * 65535 = stripe n * (2 ^ 16 - 1) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [gather_testBit, hS]
  simp only [stripe_mul_testBit (show 16 ≤ 352 by decide), decide_eq_true_eq, hL.c0_len,
    Nat.zero_add]
  constructor
  · rintro ⟨i, hi, h1, ⟨h2, h3⟩, h4⟩
    have e : i = u := by
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · omega
      · omega
    subst e
    rwa [show 16 * L.c0s.getD i 0 + (352 * k + 16 * i + j - 16 * i) =
      352 * k + 16 * L.c0s.getD i 0 + j by omega] at h4
  · intro h
    refine ⟨u, hu, by omega, ⟨by omega, by omega⟩, ?_⟩
    rwa [show 16 * L.c0s.getD u 0 + (352 * k + 16 * u + j - 16 * u) =
      352 * k + 16 * L.c0s.getD u 0 + j by omega]

theorem gather_low {L : Lane} (hL : L.Sized) {n G k u v : ℕ} (hk : k < n) (hu : u < 16)
    (hv : v < 16) :
    (gather G (stripe n * lowBits) 0 1 L.c1s 0).testBit (352*k + 16*u + v) =
      G.testBit (352*k + 16*u + L.c1s.getD v 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [gather_testBit]
  simp only [stripe_lowBits_testBit, decide_eq_true_eq, hL.c1_len, Nat.zero_add, Nat.one_mul]
  constructor
  · rintro ⟨i, hi, h1, ⟨h2, h3, h4⟩, h5⟩
    have e : i = v := by omega
    subst e
    rwa [show L.c1s.getD i 0 + (352 * k + 16 * u + i - i) = 352 * k + 16 * u + L.c1s.getD i 0 by
      omega] at h5
  · intro h
    refine ⟨v, hv, by omega, ⟨by omega, by omega, by omega⟩, ?_⟩
    rwa [show L.c1s.getD v 0 + (352 * k + 16 * u + v - v) = 352 * k + 16 * u + L.c1s.getD v 0 by
      omega]

theorem gather_low_high {L : Lane} (hL : L.Sized) {n G k i : ℕ} (hi : 256 ≤ i) (hi' : i < 352) :
    (gather G (stripe n * lowBits) 0 1 L.c1s 0).testBit (352*k + i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [gather_testBit] at h
  simp only [stripe_lowBits_testBit, decide_eq_true_eq, hL.c1_len, Nat.zero_add, Nat.one_mul] at h
  obtain ⟨v, hv, h1, ⟨h2, h3, h4⟩, _⟩ := h
  omega

theorem gather_caps {L : Lane} (hL : L.Sized) {n N k m d : ℕ} (hk : k < n) (hm : m < 32)
    (hd : d < 3) :
    (gather N (stripe n * 7) 256 3 L.mus 256).testBit (352*k + 256 + 3*m + d) =
      N.testBit (352*k + 256 + 3 * L.mus.getD m 0 + d) := by
  have hS : stripe n * 7 = stripe n * (2 ^ 3 - 1) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [gather_testBit, hS]
  simp only [stripe_mul_testBit (show 3 ≤ 352 by decide), decide_eq_true_eq, hL.mu_len]
  constructor
  · rintro ⟨i, hi, h1, ⟨h2, h3⟩, h4⟩
    have e : i = m := by
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · have y : 352 * k + 256 + 3 * m + d - (256 + 3 * i) = (3 * (m - i) + d) + 352 * k := by
          omega
        rw [y, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h3
        omega
      · have y : 352 * k + 256 + 3 * m + d - (256 + 3 * i) =
            (352 - 3 * (i - m) + d) + 352 * (k - 1) := by omega
        rw [y, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h3
        omega
    subst e
    rwa [show 256 + 3 * L.mus.getD i 0 + (352 * k + 256 + 3 * i + d - (256 + 3 * i)) =
      352 * k + 256 + 3 * L.mus.getD i 0 + d by omega] at h4
  · intro h
    refine ⟨m, hm, by omega, ⟨by omega, by omega⟩, ?_⟩
    rwa [show 256 + 3 * L.mus.getD m 0 + (352 * k + 256 + 3 * m + d - (256 + 3 * m)) =
      352 * k + 256 + 3 * L.mus.getD m 0 + d by omega]

theorem gather_caps_low {L : Lane} (hL : L.Sized) {n N k i : ℕ} (hi : i < 256) :
    (gather N (stripe n * 7) 256 3 L.mus 256).testBit (352*k + i) = false := by
  have hS : stripe n * 7 = stripe n * (2 ^ 3 - 1) := rfl
  apply Bool.eq_false_iff.mpr
  intro h
  rw [gather_testBit, hS] at h
  simp only [stripe_mul_testBit (show 3 ≤ 352 by decide), decide_eq_true_eq, hL.mu_len] at h
  obtain ⟨m, hm, h1, ⟨h2, h3⟩, _⟩ := h
  have y : 352 * k + i - (256 + 3 * m) = (96 + i - 3 * m) + 352 * (k - 1) := by omega
  rw [y, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem move_eq (L : Lane) (st N : ℕ) : move L st N =
    gather (gather N (st * 65535) 0 16 L.c0s 0) (st * lowBits) 0 1 L.c1s 0 |||
      gather N (st * 7) 256 3 L.mus 256 := rfl

/-- Point `16*u+v` of a moved field reads point `16*c0(u)+c1(v)` of the field. -/
theorem move_points {L : Lane} (hL : L.Sized) {n N k u v : ℕ} (hk : k < n) (hu : u < 16)
    (hv : v < 16) :
    (move L (stripe n) N).testBit (352*k + (16*u + v)) =
      N.testBit (352*k + (16 * L.c0s.getD u 0 + L.c1s.getD v 0)) := by
  rw [move_eq, Nat.testBit_or, ← Nat.add_assoc, gather_low hL hk hu hv,
    gather_points hL hk hu (hL.c1_lt v hv),
    show 352 * k + 16 * u + v = 352 * k + (16 * u + v) by ring, gather_caps_low hL (by omega),
    Bool.or_false, Nat.add_assoc]

/-- Bound bit `d` of mask `m` of a moved field reads mask `mu(m)` of the field. -/
theorem move_caps {L : Lane} (hL : L.Sized) {n N k m d : ℕ} (hk : k < n) (hm : m < 32)
    (hd : d < 3) :
    (move L (stripe n) N).testBit (352*k + (256 + 3*m + d)) =
      N.testBit (352*k + (256 + 3 * L.mus.getD m 0 + d)) := by
  rw [move_eq, Nat.testBit_or, gather_low_high hL (by omega) (by omega), Bool.false_or,
    show 352 * k + (256 + 3 * m + d) = 352 * k + 256 + 3 * m + d by ring,
    gather_caps hL hk hm hd]
  ring_nf

/-! ## Reading the cover -/

theorem coverOf_testBit {ok : Bool} {D X s : ℕ} (h : (coverOf ok D X).testBit s = true) :
    ok = true ∧ D.testBit s = true ∧ X.testBit s = false := by
  unfold coverOf at h
  cases ok
  · simp at h
  · change (Bool.rec (motive := fun _ => ℕ) 0 D (Nat.beq (Nat.land D X) 0)).testBit s = true at h
    rw [testBit_bool_rec, beq_eq'] at h
    by_cases hz : D &&& X = 0
    · rw [land_eq, decide_eq_true hz] at h
      refine ⟨rfl, h, ?_⟩
      have := congrArg (fun t : ℕ => t.testBit s) hz
      simp only [Nat.testBit_and, Nat.zero_testBit, h, Bool.true_and] at this
      exact this
    · rw [land_eq, decide_eq_false hz] at h
      simp at h

theorem runCover_cons (all : ℕ) (ts : List Byte) (qs : List Quad) (w : ℕ) (ws : List ℕ) (M : ℕ) :
    runCover all ts qs (w :: ws) M =
      coverOf (live w) (matchOn ts (M % 2 ^ 256) all) (excessLit qs ((M >>> 256) % 2 ^ 96)) |||
        runCover all ts qs ws (M >>> 352) := rfl

theorem runCover_testBit {all : ℕ} {ts : List Byte} {qs : List Quad} {s : ℕ} :
    ∀ {ws : List ℕ} {M : ℕ}, (runCover all ts qs ws M).testBit s = true →
      ∃ k < ws.length, live (ws.getD k 0) = true ∧
        (matchOn ts ((M >>> (352*k)) % 2 ^ 256) all).testBit s = true ∧
        (excess qs (((M >>> (352*k)) >>> 256) % 2 ^ 96)).testBit s = false
  | [], _, h => by simp [runCover] at h
  | w :: ws, M, h => by
    rw [runCover_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := coverOf_testBit h
      rw [excessLit_eq] at h3
      exact ⟨0, by simp, h1, by simpa using h2, by simpa using h3⟩
    · obtain ⟨k, hk, h1, h2, h3⟩ := runCover_testBit h
      refine ⟨k + 1, by simp; omega, by simpa using h1, ?_, ?_⟩
      · rw [show 352 * (k+1) = 352 + 352 * k by ring, Nat.shiftRight_add]
        exact h2
      · rw [show 352 * (k+1) = 352 + 352 * k by ring, Nat.shiftRight_add]
        exact h3

end MarkedTreeCut.FivePalette.Register.Tail
