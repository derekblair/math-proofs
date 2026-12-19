import MathProofs.DyadicRank.WordProbes

/-! The stored strips of a host as words at a prime. For every directed cut at
every split, the archive stores the numerator of its projection, one integer
per vertex of the source shore and element of the basis, and the determinant
of the Gram matrix of the basis (`asStrip` reads them in FromLists, and the
boards of Section 19 store them). At a prime `p`, a stored entry becomes a
word by one reduction of the integer and one product by the reciprocal of the
determinant word; the determinant is reduced and inverted once per directed
cut whose basis is nonempty. The binary columns are read from the host by
identifier and are not stored.

At rank bound `r` the stored entries of a hierarchy number at most `r` times
the vertices times the depth, the bound of the boards of Section 19, and
every entry fits the magnitude bits of the radius at `r`. So the conversion of
all stored strips costs at most twice that many cubes of the word rate at that
magnitude. At a prime coprime to the determinant, the converted words are the
first column of the stored strip: the entry of the strip is the sum over the
basis of the converted words times the binary column. -/

noncomputable section
namespace DyadicRank.Sparse
open Finset Hier
variable {I J : Type} [DecidableEq J] [Fintype J] [Fintype I] [DecidableEq I]
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The magnitude of the stored entries -/

/-- The magnitude bits of the stored entries of the strips of a host at rank
bound `r`: every numerator entry of a basis of size at most `r` is bounded by
the radius of `r`. -/
def entryBits (V : Type) [Fintype V] (r : ℕ) : ℕ := Nat.clog 2 (radius V r + 1)

theorem radius_mono (J : Type) [Fintype J] {d r : ℕ} (h : d ≤ r) : radius J d ≤ radius J r := by
  have h1 : d.factorial * limit J ^ d ≤ r.factorial * limit J ^ r :=
    Nat.mul_le_mul (Nat.factorial_le h)
      (Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h)
  exact Nat.mul_le_mul h (Nat.mul_le_mul_left _ h1)

theorem entryBits_mono (V : Type) [Fintype V] {d r : ℕ} (h : d ≤ r) :
    entryBits V d ≤ entryBits V r :=
  Nat.clog_mono_right 2 (Nat.succ_le_succ (radius_mono V h))

omit [Fintype I] in
/-- A stored entry of a basis of size at most `r` fits the magnitude bits at
`r`. -/
theorem numerator_lt_entryBits (R : I → Finset J) (s : Finset I) {r : ℕ} (hr : s.card ≤ r)
    (x : I) (y : s) : (numerator R s x y).natAbs < 2 ^ entryBits J r := by
  have h := numerator_bound R s x y
  rw [Int.abs_eq_natAbs] at h
  have h1 : (numerator R s x y).natAbs ≤ radius J s.card := Int.ofNat_le.mp h
  exact ((h1.trans (radius_mono J hr)).trans_lt (Nat.lt_succ_self _)).trans_le
    (Nat.le_pow_clog (by decide) _)

omit [Fintype I] in
/-- The determinant of the Gram matrix of a nonempty basis fits the magnitude
bits at the size of the basis. -/
theorem det_lt_entryBits (R : I → Finset J) (s : Finset I) (hs : 1 ≤ s.card) :
    ((gram R s).det).natAbs < 2 ^ entryBits J s.card := by
  have h := Gram.det_bound (gram R s) (limit J) (gram_bound R s)
  rw [Int.abs_eq_natAbs, Fintype.card_coe] at h
  have h1 : (gram R s).det.natAbs ≤ Gram.cap s.card (limit J) := Int.ofNat_le.mp h
  have h2 : Gram.cap s.card (limit J) ≤ radius J s.card := by
    unfold Gram.cap radius
    calc s.card.factorial * limit J ^ s.card
        = (1 * 1) * (s.card.factorial * limit J ^ s.card) := by ring
      _ ≤ (s.card * limit J) * (s.card.factorial * limit J ^ s.card) :=
        Nat.mul_le_mul (Nat.mul_le_mul hs (le_max_left _ _)) le_rfl
      _ = s.card * (limit J * (s.card.factorial * limit J ^ s.card)) := by ring
  exact ((h1.trans h2).trans_lt (Nat.lt_succ_self _)).trans_le (Nat.le_pow_clog (by decide) _)

/-! ### The words of the stored entries -/

/-- A prime coprime to an integer does not divide it: the integer is nonzero
in the prime field. -/
theorem int_cast_ne_zero {p : ℕ} (hpr : p.Prime) {z : ℤ} (h : p.Coprime z.natAbs) :
    (z : ZMod p) ≠ 0 := by
  intro e
  exact hpr.coprime_iff_not_dvd.mp h (Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)))

/-- The reciprocal of a stored determinant as a word at a prime at most
`2^b`: the reduced determinant to the power `p-2`, with the columns of both. -/
def inverseWord (b k p : ℕ) (hpr : p.Prime) (det : ℤ) : ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  let e := Bits.reduce b p k det
  let i := Bits.reciprocal b p e.1
  (i.1, e.2 + i.2)

/-- The reciprocal word is the reciprocal of the reduced determinant, in the
columns of the reduction and of the power. -/
theorem inverseWord_spec (b k p : ℕ) [Fact p.Prime] (hb : p ≤ 2^b) (det : ℤ)
    (hd : det.natAbs < 2^k) (hn : (det : ZMod p) ≠ 0) :
    inverseWord b k p Fact.out det =
      (((det : ZMod p)⁻¹).val, 4*(b+1)*k + 2*b*Bits.productCost b) := by
  have h1 := Bits.reduce_spec b hb k det hd
  have h2 := Bits.reciprocal_spec b hb (det : ZMod p) hn
  simp only [inverseWord, h1]
  rw [h2]

/-- A stored entry as a word at a prime at most `2^b`: the reduced integer
times the reciprocal of the determinant word, with the columns of the
reduction and of the product. -/
def entryWord (b k p : ℕ) (hpr : p.Prime) (z det : ℤ) : ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  let a := Bits.reduce b p k z
  let t := Bits.times b p a.1 b (inverseWord b k p hpr det).1
  (t.1, a.2 + t.2)

/-- The entry word is the residue of the stored entry divided by the residue
of the determinant, in the columns of the reduction and of the product. -/
theorem entryWord_spec (b k p : ℕ) [Fact p.Prime] (hb : p ≤ 2^b) (z det : ℤ)
    (hz : z.natAbs < 2^k) (hd : det.natAbs < 2^k) (hn : (det : ZMod p) ≠ 0) :
    entryWord b k p Fact.out z det =
      (((z : ZMod p) / (det : ZMod p)).val, 4*(b+1)*k + Bits.productCost b) := by
  have h1 := Bits.reduce_spec b hb k z hz
  have h2 := inverseWord_spec b k p hb det hd hn
  have h3 := Bits.times_spec b hb (z : ZMod p) (det : ZMod p)⁻¹
  simp only [entryWord, h1, congrArg Prod.fst h2]
  rw [h3]
  rfl

/-- The stored entries of the projection of a basis on words: for every vertex
and basis element, the word of the numerator entry divided by the determinant
word. -/
def numeratorWords (b k p : ℕ) (hpr : p.Prime) (R : I → Finset J) (u : Finset I) :
    Matrix I u ℕ :=
  Matrix.of fun x i => (entryWord b k p hpr (numerator R u x i) (gram R u).det).1

/-- The entry of the stored strip of a directed cut at a vertex of the source
shore, in terms of the stored table and determinant. -/
theorem asStrip_entry (K : Type) [Field K] (N : V → List V) (s t : Finset V) (x : V)
    (hx : x ∈ s) (y : V) :
    entry (asStrip K N s t) x y =
      ∑ i : (plan (support N s t) (listing s)).ids,
        ((table (support N s t) (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i : K) /
            ((gram (support N s t) (plan (support N s t) (listing s)).ids).det : K)) *
          (binary (support N s t) i.val y : K) := by
  simp only [entry, asStrip, List.map_map, Function.comp_def, dite_eq_left hx, sum_map_toList]

/-- At a prime coprime to the determinant of the Gram matrix of the basis of a
directed cut, the entry of the stored strip at a vertex of the source shore is
the sum over the basis of the stored entries on words times the binary column:
the words are the first column of the stored strip. -/
theorem asStrip_entry_words {p : ℕ} [Fact p.Prime] (b k : ℕ) (hb : p ≤ 2^b)
    (N : V → List V) (s t : Finset V) (x : V) (hx : x ∈ s) (y : V)
    (hk : entryBits V ((plan (support N s t) (listing s)).ids).card ≤ k)
    (hco : p.Coprime ((gram (support N s t) (plan (support N s t) (listing s)).ids).det).natAbs) :
    entry (asStrip (ZMod p) N s t) x y =
      ∑ i : (plan (support N s t) (listing s)).ids,
        (((numeratorWords b k p Fact.out (support N s t)
            (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i : ℕ) : ZMod p) *
          (binary (support N s t) i.val y : ZMod p)) := by
  rw [asStrip_entry (ZMod p) N s t x hx y, table_eq]
  rcases Nat.eq_zero_or_pos ((plan (support N s t) (listing s)).ids).card with h0 | hpos
  · have hu : (plan (support N s t) (listing s)).ids = ∅ := Finset.card_eq_zero.mp h0
    rw [hu]
    simp
  · have hn : ((gram (support N s t) (plan (support N s t) (listing s)).ids).det : ZMod p) ≠ 0 :=
      int_cast_ne_zero Fact.out hco
    have hz (i : (plan (support N s t) (listing s)).ids) :
        (numerator (support N s t) (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i).natAbs < 2 ^ k :=
      (numerator_lt_entryBits _ _ le_rfl _ i).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hd : ((gram (support N s t) (plan (support N s t) (listing s)).ids).det).natAbs < 2 ^ k :=
      (det_lt_entryBits _ _ hpos).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    refine sum_congr rfl fun i _ => ?_
    rw [numeratorWords, Matrix.of_apply, entryWord_spec b k p hb _ _ (hz i) hd hn]
    simp

/-! ### The columns of the conversion -/

/-- The basis of a directed cut has at most the rank of the cut. -/
theorem cut_basis_le (N : V → List V) (s t : Finset V) {r : ℕ}
    (hr : (cut (host N) s t).rank ≤ r) :
    ((plan (support N s t) (listing s)).ids).card ≤ r := by
  rw [(factor (support N s t) (listing s)).1, rows_eq]
  exact (Matrix.rank_submatrix_le _ _ _).trans hr

/-- The stored integer entries of the strips of the hierarchy of a host: for
every directed cut at every split, the numerator entries of its projection,
one per vertex of the source shore and element of its basis. -/
def stripEntries (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    stripEntries N d l + stripEntries N d r +
      l.length * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card +
      r.length * ((plan (support N r.toFinset l.toFinset) (listing r.toFinset)).ids).card

/-- At rank bound `r`, the stored entries of a hierarchy on a list of vertices
at depth `d` number at most `r` times the length of the list times `d`. -/
theorem stripEntries_le (N : V → List V) (r : ℕ) (d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) : stripEntries N d vs ≤ r * vs.length * d := by
  induction d generalizing vs with
  | zero => simp [stripEntries]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds h
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have h1 := ih (left vs) hl
    have h2 := ih (right vs) hr
    have h3 := cut_basis_le N (left vs).toFinset (right vs).toFinset hx
    have h4 := cut_basis_le N (right vs).toFinset (left vs).toFinset hy
    simp only [stripEntries]
    calc stripEntries N d (left vs) + stripEntries N d (right vs) +
          (left vs).length * ((plan (support N (left vs).toFinset (right vs).toFinset)
            (listing (left vs).toFinset)).ids).card +
          (right vs).length * ((plan (support N (right vs).toFinset (left vs).toFinset)
            (listing (right vs).toFinset)).ids).card
        ≤ r * (left vs).length * d + r * (right vs).length * d +
          (left vs).length * r + (right vs).length * r :=
          add_le_add (add_le_add (add_le_add h1 h2) (Nat.mul_le_mul_left _ h3))
            (Nat.mul_le_mul_left _ h4)
      _ = r * vs.length * (d+1) := by rw [← hlen]; ring

/-- The columns of converting the strips of one directed cut to words modulo a
prime at most `2^b`: per stored entry one reduction at `k` magnitude bits and
one product by the reciprocal of the determinant, and for a nonempty basis the
reduction of the determinant and its reciprocal. -/
def cutStripColumns (b k : ℕ) (N : V → List V) (l r : List V) : ℕ :=
  let d := ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card
  l.length * d * (4*(b+1)*k + Bits.productCost b) +
    (if d = 0 then 0 else 4*(b+1)*k + 2*b*Bits.productCost b)

/-- The conversion of one directed cut costs at most two cubes of the word
rate per stored entry. -/
theorem cutStripColumns_le (b k : ℕ) (N : V → List V) (l r : List V) :
    cutStripColumns b k N l r ≤
      2 * (l.length * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card) *
        Bits.perCube b k := by
  let d := ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card
  have hd : d ≤ l.toFinset.card := by
    rw [← Fintype.card_coe]
    exact card_le_univ _
  simp only [cutStripColumns]
  split
  · next h => rw [h]; simp
  · next h =>
    have h1d : 1 ≤ d := Nat.pos_of_ne_zero h
    have hl : 1 ≤ l.length := by
      cases l with
      | nil =>
        have h2 : d = 0 := Nat.le_zero.mp (hd.trans_eq (by simp))
        exact absurd h2 h
      | cons a l => simp
    have hld : 1 ≤ l.length * d := Nat.mul_pos hl h1d
    calc l.length * d * (4*(b+1)*k + Bits.productCost b) + (4*(b+1)*k + 2*b*Bits.productCost b)
        ≤ l.length * d * (4*(b+1)*k + Bits.productCost b) +
          l.length * d * (4*(b+1)*k + 2*b*Bits.productCost b) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hld) _
      _ = l.length * d * (2 * (4*(b+1)*k) + Bits.productCost b + 2*b*Bits.productCost b) := by ring
      _ ≤ l.length * d * (2 * Bits.perCube b k) := by
        refine Nat.mul_le_mul_left _ ?_
        have h1 : (2*b+1)*Bits.productCost b = 2*b*Bits.productCost b + Bits.productCost b := by
          ring
        unfold Bits.perCube
        omega
      _ = 2 * (l.length * d) * Bits.perCube b k := by ring

/-- The columns of converting the strips of the hierarchy of a host to words. -/
def stripColumns (b k : ℕ) (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    stripColumns b k N d (left vs) + stripColumns b k N d (right vs) +
      cutStripColumns b k N (left vs) (right vs) + cutStripColumns b k N (right vs) (left vs)

/-- At rank bound `r`, the conversion of the strips of a hierarchy on a list
of vertices at depth `d` costs at most two cubes of the word rate per stored
entry, `r` times the length of the list times the depth. -/
theorem stripColumns_le (b k : ℕ) (N : V → List V) (r : ℕ) (d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) :
    stripColumns b k N d vs ≤ 2 * Bits.perCube b k * (r * vs.length * d) := by
  induction d generalizing vs with
  | zero => simp [stripColumns]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds h
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have hcut (a c : List V) (hc : (cut (host N) a.toFinset c.toFinset).rank ≤ r) :
        cutStripColumns b k N a c ≤ 2 * Bits.perCube b k * (r * a.length) := by
      calc cutStripColumns b k N a c
          ≤ 2 * (a.length *
            ((plan (support N a.toFinset c.toFinset) (listing a.toFinset)).ids).card) *
            Bits.perCube b k := cutStripColumns_le b k N a c
        _ = 2 * Bits.perCube b k *
            (a.length * ((plan (support N a.toFinset c.toFinset) (listing a.toFinset)).ids).card) := by
          ring
        _ ≤ 2 * Bits.perCube b k * (r * a.length) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (cut_basis_le N _ _ hc)
    simp only [stripColumns]
    calc stripColumns b k N d (left vs) + stripColumns b k N d (right vs) +
          cutStripColumns b k N (left vs) (right vs) + cutStripColumns b k N (right vs) (left vs)
        ≤ 2 * Bits.perCube b k * (r * (left vs).length * d) +
          2 * Bits.perCube b k * (r * (right vs).length * d) +
          2 * Bits.perCube b k * (r * (left vs).length) +
          2 * Bits.perCube b k * (r * (right vs).length) :=
          add_le_add (add_le_add (add_le_add (ih (left vs) hl) (ih (right vs) hr))
            (hcut _ _ hx)) (hcut _ _ hy)
      _ = 2 * Bits.perCube b k * (r * vs.length * (d+1)) := by rw [← hlen]; ring

end DyadicRank.Sparse
