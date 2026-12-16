import MathProofs.PrescribedCDC.TailBits

/-!
# Comparing a product with a witness, and with its bounds

A slot passes the comparison exactly when its 256 entries spell the
witness. It shows an excess exactly when, at some mask, the joined bound
there is larger than the bound of the witness. The packed witnesses are
moved field by field. Nothing here depends on the certificate.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

set_option exponentiation.threshold 10000

/-! ## Selecting table entries -/

theorem Strip.pick_eq (s : Strip) {v : ℕ} (h : v < 16) : Strip.pick s v = s.get v := by
  interval_cases v <;> rfl

theorem Strip.lit_eq (s : Strip) (v : ℕ) : Strip.lit s v = Strip.pick s v := by
  cases v <;> rfl

theorem byteLit_eq (lo hi : Strip) (v : ℕ) : byteLit lo hi v = byteAt lo hi v := by
  cases v <;> rfl

/-- Entry `v` of a table holds the slots where the four planes spell `v`. -/
theorem nibStrip_get (all x0 x1 x2 x3 : ℕ) {v : ℕ} (hv : v < 16) (j : ℕ)
    (h0 : x0.testBit j = true → all.testBit j = true)
    (h1 : x1.testBit j = true → all.testBit j = true)
    (h2 : x2.testBit j = true → all.testBit j = true)
    (h3 : x3.testBit j = true → all.testBit j = true) :
    ((nibStrip all x0 x1 x2 x3).get v).testBit j =
      (all.testBit j && (x0.testBit j == v.testBit 0) && (x1.testBit j == v.testBit 1) &&
        (x2.testBit j == v.testBit 2) && (x3.testBit j == v.testBit 3)) := by
  revert h0 h1 h2 h3
  interval_cases v <;>
  · simp only [nibStrip, nibPairs, nibOf, Strip.get, Strip.toList, List.getD_cons_succ,
      List.getD_cons_zero, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
    generalize all.testBit j = a
    generalize x0.testBit j = c0
    generalize x1.testBit j = c1
    generalize x2.testBit j = c2
    generalize x3.testBit j = c3
    revert a c0 c1 c2 c3
    decide

/-- The tables of byte `m`: entries `8m … 8m+3` and `8m+4 … 8m+7`. -/
noncomputable def byteOf (all : ℕ) (J : Grid) (m : ℕ) : Byte :=
  ⟨nibStrip all (J.get (8*m+0)) (J.get (8*m+1)) (J.get (8*m+2)) (J.get (8*m+3)),
    nibStrip all (J.get (8*m+4)) (J.get (8*m+5)) (J.get (8*m+6)) (J.get (8*m+7))⟩

def Byte.zero : Byte := ⟨Strip.zero, Strip.zero⟩

theorem tables_eq (all : ℕ) (J : Grid) : tables all J = (List.range 32).map (byteOf all J) := by
  rcases J with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  rfl

theorem matchOn_testBit (bs : List Byte) (q acc j : ℕ) :
    (matchOn bs q acc).testBit j = true ↔ acc.testBit j = true ∧
      ∀ m < bs.length, (byteAt (bs.getD m Byte.zero).lo (bs.getD m Byte.zero).hi
        ((q >>> (8*m)) % 256)).testBit j = true := by
  induction bs generalizing q acc with
  | nil => simp [matchOn]
  | cons b bs ih =>
    change (matchOn bs (Nat.shiftRight q 8) (Nat.land (byteLit b.lo b.hi (Nat.mod q 256)) acc)).testBit j
      = true ↔ _
    rw [ih, byteLit_eq, land_eq, Nat.testBit_and, Bool.and_eq_true, mod_eq', shiftRight_eq']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h2, fun m hm => ?_⟩
      cases m with
      | zero => simpa using h1
      | succ m =>
        have := h3 m (by simpa using hm)
        rw [List.getD_cons_succ]
        rwa [← Nat.shiftRight_add, show 8 + 8 * m = 8 * (m+1) by ring] at this
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by simpa using h3 0 (by simp), h2⟩, fun m hm => ?_⟩
      have := h3 (m+1) (by simpa using hm)
      rw [List.getD_cons_succ] at this
      rwa [← Nat.shiftRight_add, show 8 + 8 * m = 8 * (m+1) by ring]

theorem low_bits {q m i : ℕ} (hi : i < 4) :
    ((q >>> (8*m)) % 256 % 16).testBit i = q.testBit (8*m+i) := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256), show (16 : ℕ) = 2 ^ 4 by rfl,
    Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftRight]

theorem high_bits {q m i : ℕ} (hi : i < 4) :
    ((q >>> (8*m)) % 256 / 16).testBit i = q.testBit (8*m+4+i) := by
  rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    show (256 : ℕ) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, decide_eq_true (by omega),
    Bool.true_and, Nat.testBit_shiftRight, Nat.add_assoc]

/-- Byte `m` passes when entries `8m … 8m+7` agree with the witness. -/
theorem byte_iff {all : ℕ} {J : Grid} {j m : ℕ} (hm : m < 32)
    (hJ : ∀ z < 256, (J.get z).testBit j = true → all.testBit j = true) (q : ℕ) :
    (byteAt (byteOf all J m).lo (byteOf all J m).hi ((q >>> (8*m)) % 256)).testBit j = true ↔
      all.testBit j = true ∧ ∀ i < 8, (J.get (8*m+i)).testBit j = q.testBit (8*m+i) := by
  have hlo : (q >>> (8*m)) % 256 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hhi : (q >>> (8*m)) % 256 / 16 < 16 := by omega
  unfold byteAt byteOf
  rw [land_eq, Nat.testBit_and, Strip.lit_eq, Strip.lit_eq, mod_eq', div_eq',
    Strip.pick_eq _ hlo, Strip.pick_eq _ hhi,
    nibStrip_get all (J.get (8*m+0)) (J.get (8*m+1)) (J.get (8*m+2)) (J.get (8*m+3)) hlo j
      (hJ _ (by omega)) (hJ _ (by omega)) (hJ _ (by omega)) (hJ _ (by omega)),
    nibStrip_get all (J.get (8*m+4)) (J.get (8*m+5)) (J.get (8*m+6)) (J.get (8*m+7)) hhi j
      (hJ _ (by omega)) (hJ _ (by omega)) (hJ _ (by omega)) (hJ _ (by omega)),
    low_bits (by decide : 0 < 4), low_bits (by decide : 1 < 4), low_bits (by decide : 2 < 4),
    low_bits (by decide : 3 < 4), high_bits (by decide : 0 < 4), high_bits (by decide : 1 < 4),
    high_bits (by decide : 2 < 4), high_bits (by decide : 3 < 4)]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha, e0⟩, e1⟩, e2⟩, e3⟩, ⟨⟨⟨⟨_, e4⟩, e5⟩, e6⟩, e7⟩⟩
    refine ⟨ha, fun i hi => ?_⟩
    interval_cases i <;> assumption
  · rintro ⟨ha, h⟩
    exact ⟨⟨⟨⟨⟨ha, h 0 (by decide)⟩, h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩,
      ⟨⟨⟨⟨ha, h 4 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩, h 7 (by decide)⟩⟩

theorem getD_tables {all : ℕ} {J : Grid} {m : ℕ} (hm : m < 32) :
    ((List.range 32).map (byteOf all J)).getD m Byte.zero = byteOf all J m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  rfl

/-- A slot matches when all 256 entries of the product agree with `q`. -/
theorem match_testBit {all : ℕ} {J : Grid} {j : ℕ}
    (hJ : ∀ z < 256, (J.get z).testBit j = true → all.testBit j = true) (q : ℕ) :
    (matchOn (tables all J) q all).testBit j = true ↔
      all.testBit j = true ∧ ∀ z < 256, (J.get z).testBit j = q.testBit z := by
  rw [matchOn_testBit, tables_eq, List.length_map, List.length_range]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun z hz => ?_⟩
    have hb := h (z / 8) (by omega)
    rw [getD_tables (by omega)] at hb
    have := ((byte_iff (show z / 8 < 32 by omega) hJ q).mp hb).2 (z % 8) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod] at this
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun m hm => ?_⟩
    rw [getD_tables hm]
    exact (byte_iff hm hJ q).mpr ⟨ha, fun i hi => h _ (by omega)⟩

end MarkedTreeCut.FivePalette.Register.Tail
