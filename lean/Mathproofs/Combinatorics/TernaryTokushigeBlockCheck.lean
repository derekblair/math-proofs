import Mathproofs.Combinatorics.TernaryTokushigeBlocks

/-!
# Tokushige's problem: a kernel check of the bands of a coalescing

`TokushigeBlocks.FirstBands` asks that the agreement bounds of a coalesced product set keep the
first three centres in their bands. This file evaluates those bounds for packed data, in a form
the kernel reduces quickly (`Nat` primitives and `Bool.rec`), and proves the evaluation sound.

The data are packed natural numbers:

* `NP`: the nine type counts in base 32 (`nOf`);
* `LB`: the block label of every type in base 9 (`βOf`);
* `G`: the set of *merged* labels, a bit mask;
* `PH`: the phase of every label in base 3 (`φOf`).

A label `b` outside `G` is *single*: `vOK` checks that every type outside a merged block carries
its own label, so the block of a single label `b` is `{b}` or empty and its bounds are the
balanced count of one symbol. Only the merged labels pay for the general bounds of
`TokushigeBlocks.agree_bounds`.

* `blockSize_eq`, `lo_eq`, `hi_eq`: the block sizes and the bounds of every label;
* `bands_sound`: `bands k NP LB G PH = true` implies `FirstBands` for the balanced counts.
-/

namespace TokushigeBlockCheck
open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks

/-! ## Kernel arithmetic -/

/-- Digit `i` of `x` in base `B`. -/
def dig (B x i : Nat) : Nat := Nat.mod (Nat.div x (Nat.pow B i)) B

theorem dig_lt (B x i : Nat) (hB : 0 < B) : dig B x i < B := Nat.mod_lt _ hB

/-- `a + b + c`. -/
def add3 (a b c : Nat) : Nat := Nat.add (Nat.add a b) c

/-- `f 0 + ⋯ + f 8`. -/
def add9 (f : Nat → Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3))
    (f 4)) (f 5)) (f 6)) (f 7)) (f 8)

/-- `bal` with kernel primitives. -/
noncomputable def balF (p φ c : Nat) : Nat :=
  Nat.add (Nat.div p 3)
    (Bool.rec 1 0 (Nat.ble (Nat.mod p 3) (Nat.mod (Nat.sub (Nat.add c 3) (Nat.mod φ 3)) 3)))

/-- `min a b`. -/
def mn (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)

/-- `lo3` with kernel primitives. -/
def lo3F (h0 h1 h2 m0 m1 m2 p : Nat) : Nat :=
  Nat.add (Nat.add (Nat.sub (Nat.add h0 m0) p) (Nat.sub (Nat.add h1 m1) p))
    (Nat.sub (Nat.add h2 m2) p)

/-- `hi3` with kernel primitives. -/
def hi3F (h0 h1 h2 m0 m1 m2 : Nat) : Nat := Nat.add (Nat.add (mn h0 m0) (mn h1 m1)) (mn h2 m2)

/-- The count of type `t` when its label is `a`, else `0`. -/
noncomputable def pk (NP LB a t : Nat) : Nat := Bool.rec 0 (dig 32 NP t) (Nat.beq (dig 9 LB t) a)

/-- The types of row `r` (letter `r` of `v₁`) with label `a`. -/
noncomputable def rowS (NP LB a r : Nat) : Nat :=
  add3 (pk NP LB a (Nat.mul 3 r)) (pk NP LB a (Nat.add (Nat.mul 3 r) 1))
    (pk NP LB a (Nat.add (Nat.mul 3 r) 2))

/-- The types of column `r` (letter `r` of `v₂`) with label `a`. -/
noncomputable def colS (NP LB a r : Nat) : Nat :=
  add3 (pk NP LB a r) (pk NP LB a (Nat.add r 3)) (pk NP LB a (Nat.add r 6))

/-- The size of the block of label `a`. -/
noncomputable def szM (NP LB a : Nat) : Nat :=
  add3 (rowS NP LB a 0) (rowS NP LB a 1) (rowS NP LB a 2)

/-- The letter `r` with `r + d ≡ c` (mod 3). -/
def rot (d c : Nat) : Nat := Nat.mod (Nat.sub (Nat.add c 3) d) 3

/-- The count of symbol `c` in the word `shiftWord d vⱼ` on the block of label `a`. -/
noncomputable def hM (NP LB a j d c : Nat) : Nat :=
  Bool.rec (Bool.rec (colS NP LB a (rot d c)) (rowS NP LB a (rot d c)) (Nat.beq j 1))
    (Bool.rec 0 (szM NP LB a) (Nat.beq c d)) (Nat.beq j 0)

/-- The lower agreement bound of a merged label. -/
noncomputable def loM (NP LB PH a j d : Nat) : Nat :=
  lo3F (hM NP LB a j d 0) (hM NP LB a j d 1) (hM NP LB a j d 2) (balF (szM NP LB a) (dig 3 PH a) 0)
    (balF (szM NP LB a) (dig 3 PH a) 1) (balF (szM NP LB a) (dig 3 PH a) 2) (szM NP LB a)

/-- The upper agreement bound of a merged label. -/
noncomputable def hiM (NP LB PH a j d : Nat) : Nat :=
  hi3F (hM NP LB a j d 0) (hM NP LB a j d 1) (hM NP LB a j d 2) (balF (szM NP LB a) (dig 3 PH a) 0)
    (balF (szM NP LB a) (dig 3 PH a) 1) (balF (szM NP LB a) (dig 3 PH a) 2)

/-- The code of the letter of `shiftWord d vⱼ` on type `t`. -/
noncomputable def sig (j d t : Nat) : Nat :=
  Nat.mod
    (Nat.add (Bool.rec (Bool.rec (Nat.mod t 3) (Nat.div t 3) (Nat.beq j 1)) 0 (Nat.beq j 0)) d) 3

/-- The size of a single label `b`: the count of type `b` when it carries its own label. -/
noncomputable def xs (NP LB b : Nat) : Nat := Bool.rec 0 (dig 32 NP b) (Nat.beq (dig 9 LB b) b)

/-- Whether label `b` is merged. -/
def gb (G b : Nat) : Bool := Nat.beq (dig 2 G b) 1

/-- The lower agreement bound of label `b`. -/
noncomputable def cLo (NP LB G PH j d b : Nat) : Nat :=
  Bool.rec (balF (xs NP LB b) (dig 3 PH b) (sig j d b)) (loM NP LB PH b j d) (gb G b)

/-- The upper agreement bound of label `b`. -/
noncomputable def cHi (NP LB G PH j d b : Nat) : Nat :=
  Bool.rec (balF (xs NP LB b) (dig 3 PH b) (sig j d b)) (hiM NP LB PH b j d) (gb G b)

/-- The band of centre `j + 1` for the symbol `d`. -/
noncomputable def okJD (k NP LB G PH j d : Nat) : Bool :=
  Bool.rec false (Nat.ble (add9 (cHi NP LB G PH j d)) (Nat.add k (Nat.add j 1)))
    (Nat.ble (Nat.add k 1) (Nat.add (add9 (cLo NP LB G PH j d)) (Nat.add j 1)))

/-- `x₀ && ⋯ && x₈`. -/
noncomputable def and9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (Bool.rec false (Bool.rec false x8 x7) x6) x5) x4) x3) x2) x1) x0

/-- The bands of the first three centres. -/
noncomputable def bands (k NP LB G PH : Nat) : Bool :=
  and9 (okJD k NP LB G PH 0 0) (okJD k NP LB G PH 0 1) (okJD k NP LB G PH 0 2)
    (okJD k NP LB G PH 1 0) (okJD k NP LB G PH 1 1) (okJD k NP LB G PH 1 2)
    (okJD k NP LB G PH 2 0) (okJD k NP LB G PH 2 1) (okJD k NP LB G PH 2 2)

/-- Type `t` carries its own label or a merged one. -/
noncomputable def vt (LB G t : Nat) : Bool :=
  Bool.rec (gb G (dig 9 LB t)) true (Nat.beq (dig 9 LB t) t)

/-- Every type carries its own label or a merged one. -/
noncomputable def vOK (LB G : Nat) : Bool :=
  and9 (vt LB G 0) (vt LB G 1) (vt LB G 2) (vt LB G 3) (vt LB G 4) (vt LB G 5) (vt LB G 6)
    (vt LB G 7) (vt LB G 8)

/-- The size of the block of label `b`. -/
noncomputable def szL (NP LB G b : Nat) : Nat := Bool.rec (xs NP LB b) (szM NP LB b) (gb G b)

/-! ## The data as functions on types -/

/-- The type counts. -/
def nOf (NP : Nat) (t : Fin 9) : Nat := dig 32 NP t.val

/-- The labels. -/
def βOf (LB : Nat) (t : Fin 9) : Fin 9 := ⟨dig 9 LB t.val, dig_lt 9 LB t.val (by decide)⟩

/-- The phases. -/
def φOf (PH : Nat) (b : Fin 9) : Nat := dig 3 PH b.val

/-! ## Rewriting the kernel forms -/

theorem brec_ble {α : Sort _} (x y : α) (a b : Nat) :
    (Bool.rec y x (Nat.ble a b) : α) = if a ≤ b then x else y := by
  cases h : Nat.ble a b
  · exact (ite_eq_right (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))).symm
  · exact (ite_eq_left (Nat.le_of_ble_eq_true h)).symm

theorem brec_beq {α : Sort _} (x y : α) (a b : Nat) :
    (Bool.rec y x (Nat.beq a b) : α) = if a = b then x else y := by
  cases h : Nat.beq a b
  · exact (ite_eq_right (Nat.ne_of_beq_eq_false h)).symm
  · exact (ite_eq_left (Nat.eq_of_beq_eq_true h)).symm

theorem brec_ble_and (x : Bool) (a b : Nat) :
    (Bool.rec false x (Nat.ble a b) : Bool) = true ↔ a ≤ b ∧ x = true := by
  rw [brec_ble]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun hx => absurd hx (by decide), fun hx => absurd hx.1 h⟩

theorem ite_congr_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : Nat) :
    (if P then x else y) = if Q then x else y := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

theorem balF_eq (p φ c : Nat) : balF p φ c = bal p φ c := by
  show p / 3 + (Bool.rec 1 0 (Nat.ble (p % 3) ((c + 3 - φ % 3) % 3)) : Nat) = _
  rw [brec_ble]
  unfold bal
  by_cases h : p % 3 ≤ (c + 3 - φ % 3) % 3
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

theorem lo3_eq (h m : ColorCounts) (p : Nat) :
    lo3 h m p = lo3F h.1 h.2.1 h.2.2 m.1 m.2.1 m.2.2 p := rfl

theorem hi3_eq (h m : ColorCounts) : hi3 h m = hi3F h.1 h.2.1 h.2.2 m.1 m.2.1 m.2.2 := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨m0, m1, m2⟩ := m
  show min h0 m0 + min h1 m1 + min h2 m2 = (h0 - (h0 - m0)) + (h1 - (h1 - m1)) + (h2 - (h2 - m2))
  omega

theorem and9_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool) :
    and9 x0 x1 x2 x3 x4 x5 x6 x7 x8 = true ↔
      x0 = true ∧ x1 = true ∧ x2 = true ∧ x3 = true ∧ x4 = true ∧ x5 = true ∧ x6 = true ∧
        x7 = true ∧ x8 = true := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;>
    cases x7 <;> cases x8 <;> decide

theorem and9_all (f : Nat → Bool)
    (h : and9 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) = true) :
    ∀ t : Fin 9, f t.val = true := by
  rw [and9_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  intro t
  match t with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8
  | ⟨n + 9, h⟩ => exact absurd h (by omega)

/-! ## Equations of the kernel forms -/

theorem typeLetter_zero (t : Fin 9) : typeLetter 0 t = 0 := rfl
theorem typeLetter_one (t : Fin 9) : typeLetter 1 t = t.val / 3 := rfl
theorem typeLetter_two (t : Fin 9) : typeLetter 2 t = t.val % 3 := rfl
theorem sig_zero (d t : Nat) : sig 0 d t = (0 + d) % 3 := rfl
theorem sig_one (d t : Nat) : sig 1 d t = (t / 3 + d) % 3 := rfl
theorem sig_two (d t : Nat) : sig 2 d t = (t % 3 + d) % 3 := rfl
theorem rot_eq (d c : Nat) : rot d c = (c + 3 - d) % 3 := rfl
theorem rowS_def (NP LB a r : Nat) :
    rowS NP LB a r = pk NP LB a (3 * r) + pk NP LB a (3 * r + 1) + pk NP LB a (3 * r + 2) := rfl
theorem colS_def (NP LB a r : Nat) :
    colS NP LB a r = pk NP LB a r + pk NP LB a (r + 3) + pk NP LB a (r + 6) := rfl
theorem szM_def (NP LB a : Nat) :
    szM NP LB a = rowS NP LB a 0 + rowS NP LB a 1 + rowS NP LB a 2 := rfl
theorem hM_one (NP LB a d c : Nat) : hM NP LB a 1 d c = rowS NP LB a (rot d c) := rfl
theorem hM_two (NP LB a d c : Nat) : hM NP LB a 2 d c = colS NP LB a (rot d c) := rfl
theorem hM_zero (NP LB a d c : Nat) : hM NP LB a 0 d c = if c = d then szM NP LB a else 0 := by
  show (Bool.rec 0 (szM NP LB a) (Nat.beq c d) : Nat) = _
  rw [brec_beq]
theorem okJD_def (k NP LB G PH j d : Nat) :
    okJD k NP LB G PH j d = (Bool.rec false (Nat.ble (add9 (cHi NP LB G PH j d)) (k + (j + 1)))
      (Nat.ble (k + 1) (add9 (cLo NP LB G PH j d) + (j + 1))) : Bool) := rfl
theorem vt_def (LB G t : Nat) :
    vt LB G t = (Bool.rec (gb G (dig 9 LB t)) true (Nat.beq (dig 9 LB t) t) : Bool) := rfl

/-! ## Sums over labels -/

theorem sum9_only (b : Fin 9) (f : Fin 9 → Nat) (h : ∀ t, t ≠ b → f t = 0) : sum9 f = f b := by
  have h' : ∀ t, f t = if b = t then f t else 0 := by
    intro t
    by_cases ht : b = t
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht, h t (fun e => ht e.symm)]
  rw [sum9_congr h', sum9_single b f]

theorem sum9_val (g : Nat → Nat) :
    sum9 (fun t => g t.val) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := rfl

theorem sum9_add9 (f : Fin 9 → Nat) (g : Nat → Nat) (h : ∀ b : Fin 9, f b = g b.val) :
    sum9 f = add9 g := by
  rw [sum9_congr h]
  rfl

/-! ## Single labels -/

/-- Under `vOK`, only type `b` can carry a single label `b`. -/
theorem only_self {LB G : Nat} (hV : vOK LB G = true) {b : Fin 9} (hg : gb G b.val = false)
    (t : Fin 9) (ht : βOf LB t = b) : t = b := by
  have hv := and9_all (vt LB G) hV t
  have hb : dig 9 LB t.val = b.val := congrArg Fin.val ht
  rw [vt_def, brec_beq] at hv
  by_cases he : dig 9 LB t.val = t.val
  · exact Fin.ext (by omega)
  · rw [ite_eq_right he, hb, hg] at hv
    exact absurd hv (by decide)

theorem xs_eq (NP LB : Nat) (b : Fin 9) :
    xs NP LB b.val = if βOf LB b = b then nOf NP b else 0 := by
  show (Bool.rec 0 (dig 32 NP b.val) (Nat.beq (dig 9 LB b.val) b.val) : Nat) = _
  rw [brec_beq]
  by_cases h : dig 9 LB b.val = b.val
  · exact (ite_eq_left h).trans (ite_eq_left (show βOf LB b = b from Fin.ext h)).symm
  · exact (ite_eq_right h).trans
      (ite_eq_right (fun e : βOf LB b = b => h (congrArg Fin.val e))).symm

theorem pk_eq (NP LB : Nat) (b t : Fin 9) :
    pk NP LB b.val t.val = if βOf LB t = b then nOf NP t else 0 := by
  show (Bool.rec 0 (dig 32 NP t.val) (Nat.beq (dig 9 LB t.val) b.val) : Nat) = _
  rw [brec_beq]
  by_cases h : dig 9 LB t.val = b.val
  · exact (ite_eq_left h).trans (ite_eq_left (show βOf LB t = b from Fin.ext h)).symm
  · exact (ite_eq_right h).trans
      (ite_eq_right (fun e : βOf LB t = b => h (congrArg Fin.val e))).symm

theorem blockSize_single {NP LB G : Nat} (hV : vOK LB G = true) {b : Fin 9}
    (hg : gb G b.val = false) : blockSize (nOf NP) (βOf LB) b = xs NP LB b.val := by
  have h0 : ∀ t, t ≠ b → (if βOf LB t = b then nOf NP t else 0) = 0 :=
    fun t ht => ite_eq_right (fun h => ht (only_self hV hg t h))
  exact (sum9_only b _ h0).trans (xs_eq NP LB b).symm

/-- The symbol counts of a word constant on the single block `b`. -/
theorem blockHist_single {NP LB G : Nat} (hV : vOK LB G = true) {b : Fin 9}
    (hg : gb G b.val = false) (s : Fin 9 → Digit) :
    blockHist (nOf NP) (βOf LB) s b =
      (if s b = .a then xs NP LB b.val else 0, if s b = .b then xs NP LB b.val else 0,
        if s b = .c then xs NP LB b.val else 0) := by
  have key : ∀ x : Digit, sum9 (fun t => if βOf LB t = b ∧ s t = x then nOf NP t else 0) =
      if s b = x then xs NP LB b.val else 0 := by
    intro x
    have h0 : ∀ t, t ≠ b → (if βOf LB t = b ∧ s t = x then nOf NP t else 0) = 0 :=
      fun t ht => ite_eq_right (fun h => ht (only_self hV hg t h.1))
    rw [sum9_only b _ h0, xs_eq]
    by_cases h1 : βOf LB b = b <;> by_cases h2 : s b = x <;> simp [h1, h2]
  unfold blockHist
  rw [key, key, key]

theorem bal_le (p φ c : Nat) : bal p φ c ≤ p := by
  unfold bal
  split <;> omega

theorem lo3_single (x φ : Nat) (σ : Digit) :
    lo3 (if σ = .a then x else 0, if σ = .b then x else 0, if σ = .c then x else 0) (balVec x φ) x =
      bal x φ (symCode σ) := by
  have h0 := bal_le x φ 0
  have h1 := bal_le x φ 1
  have h2 := bal_le x φ 2
  cases σ <;> simp [lo3, balVec, symCode] <;> omega

theorem hi3_single (x φ : Nat) (σ : Digit) :
    hi3 (if σ = .a then x else 0, if σ = .b then x else 0, if σ = .c then x else 0) (balVec x φ) =
      bal x φ (symCode σ) := by
  have h0 := bal_le x φ 0
  have h1 := bal_le x φ 1
  have h2 := bal_le x φ 2
  cases σ <;> simp [hi3, balVec, symCode] <;> omega

theorem symCode_ofCode (r : Nat) (hr : r < 3) : symCode (ofCode r) = r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem symCode_shiftLetter (j : Nat) (hj : j < 3) (d : Digit) (t : Fin 9) :
    symCode (shiftLetter j d t) = sig j (symCode d) t.val := by
  unfold shiftLetter
  rw [addDigit_code]
  have ht := t.isLt
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [typeLetter_zero, symCode_ofCode 0 (by decide), sig_zero]
  · rw [typeLetter_one, symCode_ofCode (t.val / 3) (by omega), sig_one]
  · rw [typeLetter_two, symCode_ofCode (t.val % 3) (by omega), sig_two]

theorem symCode_inj {x y : Digit} : symCode x = symCode y ↔ x = y := by
  constructor
  · cases x <;> cases y <;> simp [symCode]
  · rintro rfl
    rfl

/-! ## Merged labels -/

/-- The block sizes are the gathered sizes. -/
theorem blockSize_merged (NP LB : Nat) (b : Fin 9) :
    blockSize (nOf NP) (βOf LB) b = szM NP LB b.val := by
  have e : ∀ t : Fin 9, (if βOf LB t = b then nOf NP t else 0) = pk NP LB b.val t.val :=
    fun t => (pk_eq NP LB b t).symm
  unfold blockSize
  rw [sum9_congr e, sum9_val (fun n => pk NP LB b.val n), szM_def, rowS_def, rowS_def, rowS_def]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  omega

theorem rowS_eq (NP LB : Nat) (b : Fin 9) (r : Nat) (hr : r < 3) :
    sum9 (fun t => if βOf LB t = b ∧ t.val / 3 = r then nOf NP t else 0) = rowS NP LB b.val r := by
  have e : ∀ t : Fin 9, (if βOf LB t = b ∧ t.val / 3 = r then nOf NP t else 0) =
      if t.val / 3 = r then pk NP LB b.val t.val else 0 := by
    intro t
    rw [pk_eq]
    by_cases h1 : βOf LB t = b <;> by_cases h2 : t.val / 3 = r <;> simp [h1, h2]
  rw [sum9_congr e, sum9_val (fun n => if n / 3 = r then pk NP LB b.val n else 0), rowS_def]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp

theorem colS_eq (NP LB : Nat) (b : Fin 9) (r : Nat) (hr : r < 3) :
    sum9 (fun t => if βOf LB t = b ∧ t.val % 3 = r then nOf NP t else 0) = colS NP LB b.val r := by
  have e : ∀ t : Fin 9, (if βOf LB t = b ∧ t.val % 3 = r then nOf NP t else 0) =
      if t.val % 3 = r then pk NP LB b.val t.val else 0 := by
    intro t
    rw [pk_eq]
    by_cases h1 : βOf LB t = b <;> by_cases h2 : t.val % 3 = r <;> simp [h1, h2]
  rw [sum9_congr e, sum9_val (fun n => if n % 3 = r then pk NP LB b.val n else 0), colS_def]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp

/-- One symbol count of a merged block. -/
theorem hist_comp (NP LB : Nat) (b : Fin 9) (j : Nat) (hj : j < 3) (d x : Digit) :
    sum9 (fun t => if βOf LB t = b ∧ shiftLetter j d t = x then nOf NP t else 0) =
      hM NP LB b.val j (symCode d) (symCode x) := by
  have hd := symCode_lt d
  have hx := symCode_lt x
  have e : ∀ t : Fin 9, (if βOf LB t = b ∧ shiftLetter j d t = x then nOf NP t else 0) =
      if βOf LB t = b ∧ sig j (symCode d) t.val = symCode x then nOf NP t else 0 := by
    intro t
    refine ite_congr_iff (and_congr Iff.rfl ?_) _ _
    rw [← symCode_shiftLetter j hj d t, symCode_inj]
  rw [sum9_congr e]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [hM_zero]
    by_cases h : symCode x = symCode d
    · rw [ite_eq_left h, ← blockSize_merged NP LB b]
      unfold blockSize
      refine sum9_congr (fun t => ite_congr_iff ?_ _ _)
      rw [sig_zero]
      omega
    · rw [ite_eq_right h]
      have e0 : ∀ t : Fin 9,
          (if βOf LB t = b ∧ sig 0 (symCode d) t.val = symCode x then nOf NP t else 0) = 0 := by
        intro t
        refine ite_eq_right (fun hc => h ?_)
        have := hc.2
        rw [sig_zero] at this
        omega
      rw [sum9_congr e0]
      rfl
  · rw [hM_one, ← rowS_eq NP LB b (rot (symCode d) (symCode x)) (by rw [rot_eq]; omega)]
    refine sum9_congr (fun t => ite_congr_iff (and_congr Iff.rfl ?_) _ _)
    have := t.isLt
    rw [sig_one, rot_eq]
    omega
  · rw [hM_two, ← colS_eq NP LB b (rot (symCode d) (symCode x)) (by rw [rot_eq]; omega)]
    refine sum9_congr (fun t => ite_congr_iff (and_congr Iff.rfl ?_) _ _)
    rw [sig_two, rot_eq]
    omega

theorem blockHist_merged (NP LB : Nat) (b : Fin 9) (j : Nat) (hj : j < 3) (d : Digit) :
    blockHist (nOf NP) (βOf LB) (shiftLetter j d) b =
      (hM NP LB b.val j (symCode d) 0, hM NP LB b.val j (symCode d) 1,
        hM NP LB b.val j (symCode d) 2) := by
  unfold blockHist
  rw [hist_comp NP LB b j hj d .a, hist_comp NP LB b j hj d .b, hist_comp NP LB b j hj d .c]
  rfl

/-! ## The bounds of every label -/

/-- The block size of every label. -/
theorem blockSize_eq (NP : Nat) {LB G : Nat} (hV : vOK LB G = true) (b : Fin 9) :
    blockSize (nOf NP) (βOf LB) b = szL NP LB G b.val := by
  unfold szL
  cases hg : gb G b.val
  · exact blockSize_single hV hg
  · exact blockSize_merged NP LB b

/-- The lower bound of every label. -/
theorem lo_eq (NP PH : Nat) {LB G : Nat} (hV : vOK LB G = true) (j : Nat) (hj : j < 3)
    (d : Digit) (b : Fin 9) :
    lo3 (blockHist (nOf NP) (βOf LB) (shiftLetter j d) b)
        (balVec (blockSize (nOf NP) (βOf LB) b) (φOf PH b)) (blockSize (nOf NP) (βOf LB) b) =
      cLo NP LB G PH j (symCode d) b.val := by
  unfold φOf cLo
  cases hg : gb G b.val
  · show _ = balF (xs NP LB b.val) (dig 3 PH b.val) (sig j (symCode d) b.val)
    rw [blockHist_single hV hg, blockSize_single hV hg, lo3_single, balF_eq,
      symCode_shiftLetter j hj d b]
  · show _ = loM NP LB PH b.val j (symCode d)
    rw [blockHist_merged NP LB b j hj d, blockSize_merged, lo3_eq]
    simp only [loM, balVec, balF_eq]

/-- The upper bound of every label. -/
theorem hi_eq (NP PH : Nat) {LB G : Nat} (hV : vOK LB G = true) (j : Nat) (hj : j < 3)
    (d : Digit) (b : Fin 9) :
    hi3 (blockHist (nOf NP) (βOf LB) (shiftLetter j d) b)
        (balVec (blockSize (nOf NP) (βOf LB) b) (φOf PH b)) =
      cHi NP LB G PH j (symCode d) b.val := by
  unfold φOf cHi
  cases hg : gb G b.val
  · show _ = balF (xs NP LB b.val) (dig 3 PH b.val) (sig j (symCode d) b.val)
    rw [blockHist_single hV hg, blockSize_single hV hg, hi3_single, balF_eq,
      symCode_shiftLetter j hj d b]
  · show _ = hiM NP LB PH b.val j (symCode d)
    rw [blockHist_merged NP LB b j hj d, blockSize_merged, hi3_eq]
    simp only [hiM, balVec, balF_eq]

theorem okJD_eq (k NP LB G PH j d : Nat) :
    okJD k NP LB G PH j d = true ↔
      k + 1 ≤ add9 (cLo NP LB G PH j d) + (j + 1) ∧ add9 (cHi NP LB G PH j d) ≤ k + (j + 1) := by
  rw [okJD_def, brec_ble_and, Nat.ble_eq]

/-- **Soundness of the band check.** -/
theorem bands_sound {k NP LB G PH : Nat} (hV : vOK LB G = true)
    (hB : bands k NP LB G PH = true) :
    FirstBands k (nOf NP) (βOf LB)
      (fun b => balVec (blockSize (nOf NP) (βOf LB) b) (φOf PH b)) := by
  intro j hj d
  have hok : okJD k NP LB G PH j (symCode d) = true := by
    rw [bands, and9_eq] at hB
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hB
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases d
    · exact h00
    · exact h01
    · exact h02
    · exact h10
    · exact h11
    · exact h12
    · exact h20
    · exact h21
    · exact h22
  rw [okJD_eq] at hok
  rw [sum9_add9 _ (cLo NP LB G PH j (symCode d)) (lo_eq NP PH hV j hj d),
    sum9_add9 _ (cHi NP LB G PH j (symCode d)) (hi_eq NP PH hV j hj d)]
  exact hok

end TokushigeBlockCheck

#print axioms TokushigeBlockCheck.blockSize_eq
#print axioms TokushigeBlockCheck.lo_eq
#print axioms TokushigeBlockCheck.hi_eq
#print axioms TokushigeBlockCheck.bands_sound
