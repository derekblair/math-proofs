import MathProofs.DyadicRank.WordProbes
import MathProofs.DyadicRank.FermatFramed

/-! The stored strips of a host as words at every chosen prime. For every
directed cut at every split, the archive stores the numerator of its
projection, one integer per vertex of the source shore and element of the
basis, and the determinant of the Gram matrix of the basis (`asStrip` reads
them in FromLists, and the boards of Section 19 store them).

The stored entries are reduced once for the whole signed run, per entry by
the cheaper of two routes. One remainder tree of Section 26 over the
magnitude of the entry, run by the framed recursions, reduces it to the
words of every prime of the chosen list (`Batch.remaindersRun`): one
reduction per entry at the total length of the list, the better route when
the primes are many and wide and the entry narrow. Otherwise the magnitude
is reduced directly at every prime on words (`Bits.reduce`), one pass over
the magnitude bits per prime: `4(b+1)k` columns per prime, so one cube of
the word rate per prime. At each prime the words of a residue are then
formed by one negation of a negative entry and one product by the reciprocal
of the determinant word, the determinant being reduced and inverted once per
directed cut: at most one cube of the word rate per stored entry.

At rank bound `r` the stored entries of a hierarchy number at most `r` times
the vertices times the depth, the bound of the boards of Section 19, and
every entry fits the magnitude bits of the radius at `r`. So the words of all
residues cost at most one cube of the word rate per stored entry, and the
shared reduction at most that many times the cheaper of the `treeCube` of one
remainder tree over the list and one cube of the word rate per prime of the
list. At a prime of the list coprime to the determinant, the converted words
are the first column of the stored strip: the entry of the strip is the sum
over the basis of the converted words times the binary column.

Both routes are also laid out, as in Section 24: the direct route reads the
magnitude and writes the word at every prime, and the tree route reads the
magnitude once and, per modulus, reads the modulus and writes its residue
word (`directLog`, `treeLog`). Charging each access its bits, an address of
`a` bits and one control step gives the laid cube of each route
(`directLaidCube`, `treeLaidCube`), and the laid shared reduction takes the
route with the smaller laid bound (`entrySharedLaid`, `laidCube`): per stored
entry at most two cubes of the word rate and twice the address width plus two
per prime. -/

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

/-! ### The words of the stored entries from their residues -/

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

/-- A stored entry as a word at a prime from the word of its magnitude at that
prime: negated when the entry is negative, times the reciprocal of the
determinant word, with the columns of the products. -/
def entryWordOf (b p : ℕ) (hpr : p.Prime) (z : ℤ) (a inv : ℕ) : ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  let s := if z < 0 then Bits.times b p (p-1) b a else (a, 0)
  let t := Bits.times b p s.1 b inv
  (t.1, s.2 + t.2)

/-- The columns of a power do not depend on its word: two products per bit. -/
private theorem power_columns (b p x : ℕ) : ∀ (m y : ℕ),
    (Bits.power b p x m y).2 = 2 * m * Bits.productCost b := by
  intro m
  induction m with
  | zero => intro y; simp [Bits.power]
  | succ m ih =>
    intro y
    simp only [Bits.power, ih, Bits.times_cost]
    unfold Bits.productCost
    ring

/-- The reciprocal word costs the reduction and the power, whatever the
determinant. -/
theorem inverseWord_columns (b k p : ℕ) (hpr : p.Prime) (det : ℤ) :
    (inverseWord b k p hpr det).2 = 4*(b+1)*k + 2*b*Bits.productCost b := by
  have h1 : (Bits.reduce b p k det).2 = 4*(b+1)*k := by
    simp only [Bits.reduce]
    exact Bits.times_cost b p _ _ _
  simp only [inverseWord, h1, Bits.reciprocal, power_columns]

/-- The entry word is the residue of the stored entry divided by the residue
of the determinant, in the columns of at most two products. -/
theorem entryWordOf_spec (b : ℕ) [Fact p.Prime] (hb : p ≤ 2^b) (z det : ℤ) (a inv : ℕ)
    (ha : a = ((z.natAbs : ZMod p)).val) (hinv : inv = ((det : ZMod p)⁻¹).val) :
    entryWordOf b p Fact.out z a inv =
      (((z : ZMod p) / (det : ZMod p)).val,
        (if z < 0 then Bits.productCost b else 0) + Bits.productCost b) := by
  have hcast : (z.natAbs : ZMod p) = (if z < 0 then -(z : ZMod p) else (z : ZMod p)) := by
    split
    · next hn' =>
      have he : (z.natAbs : ℤ) = -z := by omega
      exact by simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
    · next hn' =>
      have he : (z.natAbs : ℤ) = z := by omega
      exact by simpa using congrArg (fun z : ℤ => (z : ZMod p)) he
  simp only [entryWordOf]
  by_cases hn' : z < 0
  · rw [ite_eq_left hn', ite_eq_left hn', ← Bits.neg_one_word (p := p), ha,
      Bits.times_spec b hb, neg_one_mul, hcast, ite_eq_left hn', neg_neg, hinv,
      Bits.times_spec b hb, div_eq_mul_inv]
    rfl
  · rw [ite_eq_right hn', ite_eq_right hn', ha, hcast, ite_eq_right hn', hinv,
      Bits.times_spec b hb, div_eq_mul_inv]
    rfl

/-- The columns of a word formed from a residue are at most two products. -/
theorem entryWordOf_columns (b p : ℕ) (hpr : p.Prime) (z : ℤ) (a inv : ℕ) :
    (entryWordOf b p hpr z a inv).2 =
      (if z < 0 then Bits.productCost b else 0) + Bits.productCost b := by
  simp only [entryWordOf]
  split
  · simp only [Bits.times_cost]
    rfl
  · simp only [Bits.times_cost]
    rfl

/-! ### The stored entries reduced once for the whole run -/

/-- A stored entry at the primes of a list: the words of the magnitude of the
entry at every prime of the list, by one remainder tree over the magnitude run
by the framed recursions (Section 26); with the sign of the entry and the
columns of the tree. -/
def entryResidues (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  let t := Batch.remaindersRun Fermat.framed Fermat.framedDivider ps z.natAbs
  (t.1, decide (z < 0), t.2)

/-- The shared reduction returns the residues of the magnitude at the primes
of the list. -/
theorem entryResidues_words (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (z : ℤ) :
    (entryResidues ps z).1 = ps.map (z.natAbs % ·) :=
  (Batch.remainders_framed ps h z.natAbs).1

/-- The sign kept with the residues is the sign of the entry. -/
theorem entryResidues_sign (ps : List ℕ) (z : ℤ) :
    (entryResidues ps z).2.1 = decide (z < 0) := rfl

/-- The columns of the shared reduction of one entry are those of its
remainder tree, within the bound of `Batch.remainders_framed`. -/
theorem entryResidues_columns (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (z : ℤ) :
    (entryResidues ps z).2.2 ≤
      Newton.framedRate Fermat.framedRate (Batch.bits z.natAbs + ((ps.map Batch.bits).sum + 1)) +
        3 * Nat.clog 2 ps.length *
          Newton.framedRate Fermat.framedRate (2 * ((ps.map Batch.bits).sum + 1)) :=
  (Batch.remainders_framed ps h z.natAbs).2

/-- The columns of one remainder tree over a list of at most `T` moduli of at
most `2^b` bits, reducing an integer of at most `k` magnitude bits: the bound
of `Batch.remainders_framed`, the root reduction at the total length and the
descent. -/
def treeCube (b k T : ℕ) : ℕ :=
  Newton.framedRate Fermat.framedRate (k + (T * (b+1) + 1)) +
    3 * Nat.clog 2 T * Newton.framedRate Fermat.framedRate (2 * (T * (b+1) + 1))

theorem treeCube_pos (b k T : ℕ) : 0 < treeCube b k T := by
  have hX : 0 < k + (T * (b+1) + 1) := by omega
  have h1 : 0 < Newton.framedRate Fermat.framedRate (k + (T * (b+1) + 1)) := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hq := Fermat.framed_quasi_le (k + (T * (b+1) + 1))
    rw [h0] at hq
    have h2 : 0 < (k + (T * (b+1) + 1)) * (Nat.clog 2 (k + (T * (b+1) + 1)) + 1) :=
      Nat.mul_pos hX (Nat.succ_pos _)
    omega
  unfold treeCube
  omega

private theorem sum_bits_le (ps : List ℕ) (b : ℕ) (hp : ∀ q ∈ ps, q ≤ 2^b) :
    (ps.map Batch.bits).sum ≤ ps.length * (b+1) := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : Batch.bits q ≤ b + 1 := Batch.bits_le (by
      have hq := hp q List.mem_cons_self
      have h2 : 0 < 2^b := pow_pos (by decide) b
      rw [pow_succ]
      omega)
    have h2 := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    have e : (ps.length + 1) * (b+1) = ps.length * (b+1) + (b+1) := by ring
    omega

/-- One stored entry of at most `k` magnitude bits is reduced to the words of
at most `T` primes of at most `2^b` bits within `treeCube`. -/
theorem entryResidues_le (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b)
    (hlt : ps.length ≤ T) {z : ℤ} (hz : z.natAbs < 2^k) :
    (entryResidues ps z).2.2 ≤ treeCube b k T := by
  have hM : Batch.Rate (Newton.framedRate Fermat.framedRate) :=
    Newton.framedRate_spec Fermat.framedRate_spec
  have h1 : Batch.bits z.natAbs ≤ k := Batch.bits_le hz
  have h2 : (ps.map Batch.bits).sum ≤ T * (b+1) :=
    (sum_bits_le ps b hp).trans (Nat.mul_le_mul_right _ hlt)
  have h3 : Nat.clog 2 ps.length ≤ Nat.clog 2 T := Nat.clog_mono_right 2 hlt
  refine (entryResidues_columns ps h z).trans ?_
  unfold treeCube
  have e1 : Newton.framedRate Fermat.framedRate (Batch.bits z.natAbs + ((ps.map Batch.bits).sum + 1)) ≤
      Newton.framedRate Fermat.framedRate (k + (T * (b+1) + 1)) :=
    hM.mono (by omega)
  have e2 : Newton.framedRate Fermat.framedRate (2 * ((ps.map Batch.bits).sum + 1)) ≤
      Newton.framedRate Fermat.framedRate (2 * (T * (b+1) + 1)) :=
    hM.mono (by omega)
  have e3 : 3 * Nat.clog 2 ps.length *
      Newton.framedRate Fermat.framedRate (2 * ((ps.map Batch.bits).sum + 1)) ≤
      3 * Nat.clog 2 T * Newton.framedRate Fermat.framedRate (2 * (T * (b+1) + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) e2
  omega

/-! ### The direct reduction on words -/

/-- The columns of one direct reduction of an integer of at most `k` magnitude
bits at a prime of at most `2^b` bits: `Bits.reduce`, one pass over the
magnitude bits on words. -/
def reduceCube (b k : ℕ) : ℕ := 4*(b+1)*k

/-- One cube of the word rate pays for one direct reduction. -/
theorem reduceCube_le_perCube (b k : ℕ) : reduceCube b k ≤ Bits.perCube b k := by
  unfold Bits.perCube Bits.cellCost reduceCube
  omega

/-- One direct reduction of the magnitude of a stored entry at a prime: the
word of the magnitude, and nothing at a composite modulus. -/
def directWord (b k p : ℕ) (z : ℤ) : ℕ :=
  if _h : p.Prime then (Bits.reduce b p k (z.natAbs : ℤ)).1 else 0

/-- At a prime of at most `2^b` bits the direct reduction is the residue of the
magnitude. -/
theorem directWord_eq (b k p : ℕ) (z : ℤ) (hpr : p.Prime) (hb : p ≤ 2^b)
    (hz : z.natAbs < 2^k) : directWord b k p z = z.natAbs % p := by
  rw [directWord, dite_eq_left hpr]
  have h2 := @Bits.reduce_spec p ⟨hpr⟩ b hb k (z.natAbs : ℤ) hz
  simp only [h2, Int.cast_natCast, ZMod.val_natCast]

/-- A stored entry at the primes of a list directly: the word of the magnitude
of the entry at every prime of the list by `Bits.reduce` on words, with the
sign of the entry and the columns of the reductions, one per prime of the
list. -/
def entryDirect (b k : ℕ) (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  (ps.map (fun p => directWord b k p z), decide (z < 0), ps.length * reduceCube b k)

/-- The direct reduction returns the residues of the magnitude at the primes
of the list. -/
theorem entryDirect_words (b k : ℕ) (ps : List ℕ) (z : ℤ) (hpr : ∀ q ∈ ps, q.Prime)
    (hb : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entryDirect b k ps z).1 = ps.map (z.natAbs % ·) := by
  rw [entryDirect]
  exact List.map_congr_left fun p hp => directWord_eq b k p z (hpr p hp) (hb p hp) hz

/-- The sign kept by the direct reduction is the sign of the entry. -/
theorem entryDirect_sign (b k : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryDirect b k ps z).2.1 = decide (z < 0) := rfl

/-- The direct reduction costs one pass over the magnitude bits per prime of
the list. -/
theorem entryDirect_columns (b k : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryDirect b k ps z).2.2 = ps.length * reduceCube b k := rfl

/-! ### The shared reduction by the cheaper route -/

/-- The columns of the shared reduction of one stored entry of at most `k`
magnitude bits at at most `T` primes of at most `2^b` bits: the cheaper of
one remainder tree over the whole list and the direct reduction at every
prime. -/
def sharedCube (b k T : ℕ) : ℕ := min (treeCube b k T) (T * reduceCube b k)

theorem sharedCube_le_tree (b k T : ℕ) : sharedCube b k T ≤ treeCube b k T :=
  Nat.min_le_left _ _

theorem sharedCube_le_direct (b k T : ℕ) : sharedCube b k T ≤ T * reduceCube b k :=
  Nat.min_le_right _ _

/-- The shared reduction of one entry is at most one cube of the word rate per
prime of the list: the direct route is within the residue cube rate. -/
theorem sharedCube_le_cube (b k T : ℕ) : sharedCube b k T ≤ T * Bits.perCube b k :=
  (sharedCube_le_direct b k T).trans (Nat.mul_le_mul_left _ (reduceCube_le_perCube b k))

theorem treeCube_mono (b k : ℕ) {T T' : ℕ} (h : T ≤ T') : treeCube b k T ≤ treeCube b k T' := by
  have hM : Batch.Rate (Newton.framedRate Fermat.framedRate) :=
    Newton.framedRate_spec Fermat.framedRate_spec
  have m1 : T * (b+1) ≤ T' * (b+1) := Nat.mul_le_mul_right _ h
  unfold treeCube
  have e1 : Newton.framedRate Fermat.framedRate (k + (T * (b+1) + 1)) ≤
      Newton.framedRate Fermat.framedRate (k + (T' * (b+1) + 1)) := hM.mono (by omega)
  have e2 : Newton.framedRate Fermat.framedRate (2 * (T * (b+1) + 1)) ≤
      Newton.framedRate Fermat.framedRate (2 * (T' * (b+1) + 1)) := hM.mono (by omega)
  have e3 : 3 * Nat.clog 2 T *
      Newton.framedRate Fermat.framedRate (2 * (T * (b+1) + 1)) ≤
      3 * Nat.clog 2 T' * Newton.framedRate Fermat.framedRate (2 * (T' * (b+1) + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 h)) e2
  omega

theorem sharedCube_mono (b k : ℕ) {T T' : ℕ} (h : T ≤ T') : sharedCube b k T ≤ sharedCube b k T' :=
  min_le_min (treeCube_mono b k h) (Nat.mul_le_mul_right _ h)

/-- The shared reduction of one stored entry at the primes of a list: the
remainder tree over the whole list when its columns are at most those of the
direct reduction at every prime, and otherwise the direct reduction; with the
words of the magnitude, the sign and the columns of the route taken. The two
bounds depend on the widths alone, so the choice compares them. -/
def entryShared (b k : ℕ) (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  if treeCube b k ps.length ≤ ps.length * reduceCube b k then entryResidues ps z
    else entryDirect b k ps z

/-- Both routes return the residues of the magnitude at the primes of the
list. -/
theorem entryShared_words (b k : ℕ) (ps : List ℕ) (z : ℤ) (h : ∀ q ∈ ps, 0 < q)
    (hpr : ∀ q ∈ ps, q.Prime) (hb : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entryShared b k ps z).1 = ps.map (z.natAbs % ·) := by
  rw [entryShared]
  split
  · exact entryResidues_words ps h z
  · exact entryDirect_words b k ps z hpr hb hz

/-- The sign kept by the shared reduction is the sign of the entry. -/
theorem entryShared_sign (b k : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryShared b k ps z).2.1 = decide (z < 0) := by
  rw [entryShared]
  split
  · exact entryResidues_sign ps z
  · rfl

/-- The columns of the shared reduction of one entry of at most `k` magnitude
bits are within the cheaper cube, for a list of positive moduli of at most
`2^b` bits. -/
theorem entryShared_le (b k : ℕ) (ps : List ℕ) (z : ℤ) (h : ∀ q ∈ ps, 0 < q)
    (hp : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entryShared b k ps z).2.2 ≤ sharedCube b k ps.length := by
  rw [entryShared]
  unfold sharedCube
  split
  · next ht =>
    rw [min_eq_left ht]
    exact entryResidues_le ps h hp le_rfl hz
  · next hd =>
    rw [min_eq_right (le_of_lt (Nat.not_le.mp hd))]
    exact (entryDirect_columns b k ps z).le

/-- The word of the magnitude of a stored entry at the `j`-th place of a list:
the `j`-th word of the shared reduction. -/
def residueAt (b k : ℕ) (ps : List ℕ) (z : ℤ) (j : ℕ) : ℕ := ((entryShared b k ps z).1)[j]!

/-- The word of the shared reduction at the `j`-th prime of a list of positive
moduli is the residue of the magnitude at that prime, that prime being at
most `2^b` bits. -/
theorem residueAt_eq (b k : ℕ) (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (z : ℤ) (j : ℕ)
    (hj : j < ps.length) (hpr : (ps.get ⟨j, hj⟩).Prime) (hb : ps.get ⟨j, hj⟩ ≤ 2^b)
    (hz : z.natAbs < 2^k) : residueAt b k ps z j = z.natAbs % ps.get ⟨j, hj⟩ := by
  show ((entryShared b k ps z).1)[j]! = _
  rw [entryShared]
  split
  · next ht =>
    have e : (entryResidues ps z).1 = ps.map (z.natAbs % ·) := entryResidues_words ps h z
    rw [e]
    simp only [hj, List.length_map, getElem!_pos, List.getElem_map]
    rfl
  · next hd =>
    show (ps.map (fun p => directWord b k p z))[j]! = _
    simp only [hj, List.length_map, getElem!_pos, List.getElem_map]
    exact directWord_eq b k _ z hpr hb hz

/-! ### A stored entry as a word at a prime of the list -/

/-- A stored entry as a word at the `j`-th prime of a list: its residue of the
shared reduction at that prime, negated for a negative entry, times the
reciprocal of the determinant word; with the columns of the products. -/
def entryWordAt (b k : ℕ) (ps : List ℕ) (det z : ℤ) (j : ℕ) (hj : j < ps.length)
    (hpr : (ps.get ⟨j, hj⟩).Prime) : ℕ × ℕ :=
  entryWordOf b (ps.get ⟨j, hj⟩) hpr z (residueAt b k ps z j)
    (inverseWord b k (ps.get ⟨j, hj⟩) hpr det).1

/-- The columns of a word formed at a prime of the list are at most two
products. -/
theorem entryWordAt_columns (b k : ℕ) (ps : List ℕ) (det z : ℤ) (j : ℕ) (hj : j < ps.length)
    (hpr : (ps.get ⟨j, hj⟩).Prime) :
    (entryWordAt b k ps det z j hj hpr).2 =
      (if z < 0 then Bits.productCost b else 0) + Bits.productCost b := by
  simp only [entryWordAt, entryWordOf_columns]

/-! ### The basis of a directed cut and the count of its entries -/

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

/-! ### The shared reduction of the strips of the hierarchy -/

/-- The stored entries of a directed cut at the primes of a list, reduced by
the shared reduction, on words of `b` bits for entries of at most `k`
magnitude bits. -/
def cutResidues (b k : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) :
    ∀ (_x : l.toFinset) (_i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids),
      List ℕ × Bool × ℕ :=
  fun x i => entryShared b k ps
    (numerator (support N l.toFinset r.toFinset)
      (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)

/-- The columns of the shared reduction of the stored entries of a directed
cut. -/
def cutSharedColumns (b k : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) : ℕ :=
  ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
    (cutResidues b k ps N l r x i).2.2

/-- The shared reduction of the strips of a directed cut costs at most the
cheaper cube per stored entry, for at most `T` primes. -/
theorem cutSharedColumns_le (b k : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) {r' : ℕ}
    (hr : ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card ≤ r')
    (hk : entryBits V r' ≤ k) :
    cutSharedColumns b k ps N l r ≤
      l.toFinset.card * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
        sharedCube b k T := by
  have hle : ∀ x : l.toFinset,
      ∀ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
      (cutResidues b k ps N l r x i).2.2 ≤ sharedCube b k T := by
    intro x i
    have hz := numerator_lt_entryBits (support N l.toFinset r.toFinset)
      (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids hr x i
    exact (entryShared_le b k ps _ h hp
      (hz.trans_le (Nat.pow_le_pow_right (by decide) hk))).trans (sharedCube_mono b k hlt)
  unfold cutSharedColumns
  calc ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        (cutResidues b k ps N l r x i).2.2
      ≤ ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        sharedCube b k T :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hle x i
    _ = l.toFinset.card *
          ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
          sharedCube b k T := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
          Nat.cast_id]
        ring

/-- The columns of the shared reduction of the strips of the hierarchy of a
host to the words of the primes of a list. -/
def sharedColumnsOf (b k : ℕ) (ps : List ℕ) (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    sharedColumnsOf b k ps N d l + sharedColumnsOf b k ps N d r +
      cutSharedColumns b k ps N l r + cutSharedColumns b k ps N r l

/-- At rank bound `r`, the shared reduction of the strips of a hierarchy on a
list of vertices at depth `d` costs at most `r` times the length of the list
times the depth times the cheaper cube, for a list of at most `T` primes. -/
theorem sharedColumnsOf_le (b k : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    sharedColumnsOf b k ps N d vs ≤ (r * vs.length * d) * sharedCube b k T := by
  induction d generalizing vs with
  | zero => simp [sharedColumnsOf]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds hb
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have hcut (a c : List V) (hc : (cut (host N) a.toFinset c.toFinset).rank ≤ r) :
        cutSharedColumns b k ps N a c ≤ (r * a.length) * sharedCube b k T := by
      refine (cutSharedColumns_le b k ps N a c T h hp hlt (cut_basis_le N _ _ hc) hk).trans ?_
      have hcard : a.toFinset.card ≤ a.length := a.toFinset_card_le
      have hmul : a.toFinset.card *
          ((plan (support N a.toFinset c.toFinset) (listing a.toFinset)).ids).card ≤
          a.toFinset.card * r :=
        Nat.mul_le_mul_left _ (cut_basis_le N _ _ hc)
      rw [Nat.mul_comm r a.length]
      exact (Nat.mul_le_mul_right (sharedCube b k T) hmul).trans
        (Nat.mul_le_mul_right (sharedCube b k T) (Nat.mul_le_mul_right r hcard))
    simp only [sharedColumnsOf]
    calc sharedColumnsOf b k ps N d (left vs) + sharedColumnsOf b k ps N d (right vs) +
          cutSharedColumns b k ps N (left vs) (right vs) +
          cutSharedColumns b k ps N (right vs) (left vs)
      ≤ (r * (left vs).length * d) * sharedCube b k T +
          (r * (right vs).length * d) * sharedCube b k T +
          (r * (left vs).length) * sharedCube b k T +
          (r * (right vs).length) * sharedCube b k T :=
        add_le_add (add_le_add (add_le_add (ih (left vs) hl) (ih (right vs) hr))
          (hcut _ _ hx)) (hcut _ _ hy)
      _ = (r * vs.length * (d+1)) * sharedCube b k T := by rw [← hlen]; ring

/-- By the remainder tree alone the shared reduction costs at most `r` times
the length of the list times the depth `treeCube`s. -/
theorem sharedColumnsOf_le_tree (b k : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    sharedColumnsOf b k ps N d vs ≤ (r * vs.length * d) * treeCube b k T :=
  (sharedColumnsOf_le b k ps N T h hp hlt r hk d vs hb).trans
    (Nat.mul_le_mul_left (r * vs.length * d) (sharedCube_le_tree b k T))

/-- By the direct reduction the shared reduction costs at most one cube of the
word rate per stored entry and per prime of the list. -/
theorem sharedColumnsOf_le_cube (b k : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    sharedColumnsOf b k ps N d vs ≤ (r * vs.length * d) * (T * Bits.perCube b k) :=
  (sharedColumnsOf_le b k ps N T h hp hlt r hk d vs hb).trans
    (Nat.mul_le_mul_left (r * vs.length * d) (sharedCube_le_cube b k T))

/-! ### The layout of the direct reduction -/

/-- The accesses of the direct reduction of one stored entry of at most `k`
magnitude bits at the primes of a list, on words of `b` bits: per prime the
read of the magnitude, of `k` bits, and the write of the word, of `b` bits. -/
def directLog (b k : ℕ) (ps : List ℕ) : List ℕ := ps.flatMap (fun _ => [k, b])

/-- The bits read or written by the direct reduction: the magnitude and the
word per prime of the list. -/
theorem directLog_sum (b k : ℕ) (ps : List ℕ) : (directLog b k ps).sum = ps.length * (k + b) := by
  induction ps with
  | nil => simp [directLog]
  | cons p ps ih =>
    simp only [directLog] at ih ⊢
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, List.length_cons, ih]
    ring

/-- The direct reduction makes two accesses per prime of the list. -/
theorem directLog_length (b k : ℕ) (ps : List ℕ) : (directLog b k ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [directLog]
  | cons p ps ih =>
    simp only [directLog] at ih ⊢
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil, ih]
    ring

/-- The direct reduction with its layout: the words and the sign of the entry,
and for columns the reductions, the bits read or written, an address of `a`
bits and one control step per access. -/
def entryLaid (b k a : ℕ) (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  let d := entryDirect b k ps z
  (d.1, d.2.1, d.2.2 + (directLog b k ps).sum + (a + 1) * (directLog b k ps).length)

/-- The laid reduction returns the residues of the magnitude at the primes of
the list. -/
theorem entryLaid_words (b k a : ℕ) (ps : List ℕ) (z : ℤ) (hpr : ∀ q ∈ ps, q.Prime)
    (hb : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entryLaid b k a ps z).1 = ps.map (z.natAbs % ·) :=
  entryDirect_words b k ps z hpr hb hz

/-- The sign kept by the laid reduction is the sign of the entry. -/
theorem entryLaid_sign (b k a : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryLaid b k a ps z).2.1 = decide (z < 0) := rfl

/-- The laid reduction costs, per prime of the list, the pass over the
magnitude bits, the magnitude read and the word written, and two accesses of
one address of `a` bits and one control step each. -/
theorem entryLaid_columns (b k a : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryLaid b k a ps z).2.2 = ps.length * (4*(b+1)*k + (k + b) + (a + 1) * 2) := by
  simp only [entryLaid, entryDirect_columns, directLog_sum, directLog_length, reduceCube]
  ring

/-- With its layout the direct reduction costs, per prime of the list, at most
two cubes of the word rate and twice the address width plus two. -/
theorem entryLaid_le (b k a : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryLaid b k a ps z).2.2 ≤ ps.length * (2 * Bits.perCube b k + 2 * a + 2) := by
  have hk : k ≤ 4*(b+1)*k := Nat.le_mul_of_pos_left k (by omega)
  rw [entryLaid_columns]
  refine Nat.mul_le_mul_left _ ?_
  unfold Bits.perCube Bits.cellCost
  omega

/-- The columns of the laid direct reduction of the stored entries of a
directed cut. -/
def cutLaidColumns (b k a : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) : ℕ :=
  ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
    (entryLaid b k a ps
      (numerator (support N l.toFinset r.toFinset)
        (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2

/-- The laid direct reduction of the strips of a directed cut costs at most two
cubes of the word rate and twice the address width plus two per stored entry
and per prime, for at most `T` primes. -/
theorem cutLaidColumns_le (b k a : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) (T : ℕ)
    (hlt : ps.length ≤ T) :
    cutLaidColumns b k a ps N l r ≤
      l.toFinset.card * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
        (T * (2 * Bits.perCube b k + 2 * a + 2)) := by
  have hle : ∀ x : l.toFinset,
      ∀ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
      (entryLaid b k a ps
        (numerator (support N l.toFinset r.toFinset)
          (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2 ≤
        T * (2 * Bits.perCube b k + 2 * a + 2) := fun x i =>
    (entryLaid_le b k a ps _).trans (Nat.mul_le_mul_right _ hlt)
  unfold cutLaidColumns
  calc ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        (entryLaid b k a ps
          (numerator (support N l.toFinset r.toFinset)
            (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2
      ≤ ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        T * (2 * Bits.perCube b k + 2 * a + 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hle x i
    _ = l.toFinset.card *
          ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
          (T * (2 * Bits.perCube b k + 2 * a + 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
          Nat.cast_id]
        ring

/-- The columns of the laid direct reduction of the strips of the hierarchy of
a host at the primes of a list. -/
def laidColumnsOf (b k a : ℕ) (ps : List ℕ) (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    laidColumnsOf b k a ps N d l + laidColumnsOf b k a ps N d r +
      cutLaidColumns b k a ps N l r + cutLaidColumns b k a ps N r l

/-- At rank bound `r`, the laid direct reduction of the strips of a hierarchy
on a list of vertices at depth `d` costs at most `r` times the length of the
list times the depth times, per prime, two cubes of the word rate and twice
the address width plus two, for at most `T` primes. -/
theorem laidColumnsOf_le (b k a : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (hlt : ps.length ≤ T) (r : ℕ) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    laidColumnsOf b k a ps N d vs ≤ (r * vs.length * d) * (T * (2 * Bits.perCube b k + 2 * a + 2)) := by
  induction d generalizing vs with
  | zero => simp [laidColumnsOf]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds hb
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have hcut (c : List V) (hc' : List V) (hc : (cut (host N) c.toFinset hc'.toFinset).rank ≤ r) :
        cutLaidColumns b k a ps N c hc' ≤ (r * c.length) * (T * (2 * Bits.perCube b k + 2 * a + 2)) := by
      refine (cutLaidColumns_le b k a ps N c hc' T hlt).trans ?_
      have hcard : c.toFinset.card ≤ c.length := c.toFinset_card_le
      have hmul : c.toFinset.card *
          ((plan (support N c.toFinset hc'.toFinset) (listing c.toFinset)).ids).card ≤
          c.toFinset.card * r :=
        Nat.mul_le_mul_left _ (cut_basis_le N _ _ hc)
      rw [Nat.mul_comm r c.length]
      exact (Nat.mul_le_mul_right _ hmul).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r hcard))
    simp only [laidColumnsOf]
    calc laidColumnsOf b k a ps N d (left vs) + laidColumnsOf b k a ps N d (right vs) +
          cutLaidColumns b k a ps N (left vs) (right vs) +
          cutLaidColumns b k a ps N (right vs) (left vs)
      ≤ (r * (left vs).length * d) * (T * (2 * Bits.perCube b k + 2 * a + 2)) +
          (r * (right vs).length * d) * (T * (2 * Bits.perCube b k + 2 * a + 2)) +
          (r * (left vs).length) * (T * (2 * Bits.perCube b k + 2 * a + 2)) +
          (r * (right vs).length) * (T * (2 * Bits.perCube b k + 2 * a + 2)) :=
        add_le_add (add_le_add (add_le_add (ih (left vs) hl) (ih (right vs) hr))
          (hcut _ _ hx)) (hcut _ _ hy)
      _ = (r * vs.length * (d+1)) * (T * (2 * Bits.perCube b k + 2 * a + 2)) := by rw [← hlen]; ring

/-! ### The layout of the remainder-tree route -/

/-- The accesses of the remainder-tree route of one stored entry of at most
`k` magnitude bits over a list of `T` moduli of at most `2^b` bits: the read
of the magnitude, and per modulus the read of the modulus, of `b+1` bits, and
the write of its residue word, of `b` bits. -/
def treeLog (b k T : ℕ) : List ℕ := k :: (List.range T).flatMap (fun _ => [b + 1, b])

/-- The bits read or written by the tree route: the magnitude once, and per
modulus the modulus and its residue word. -/
theorem treeLog_sum (b k T : ℕ) : (treeLog b k T).sum = k + T * (2 * b + 1) := by
  induction T with
  | zero => simp [treeLog]
  | succ T ih =>
    simp only [treeLog, List.range_succ, List.flatMap_append] at ih ⊢
    simp only [List.sum_cons, List.sum_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.sum_nil] at ih ⊢
    have e : (T + 1) * (2 * b + 1) = T * (2 * b + 1) + (2 * b + 1) := by ring
    omega

/-- The tree route makes two accesses per modulus and one read of the
magnitude. -/
theorem treeLog_length (b k T : ℕ) : (treeLog b k T).length = 2 * T + 1 := by
  induction T with
  | zero => simp [treeLog]
  | succ T ih =>
    simp only [treeLog, List.range_succ, List.flatMap_append] at ih ⊢
    simp only [List.length_cons, List.length_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_nil] at ih ⊢
    omega

/-- The columns of the remainder-tree route of one entry with its layout: the
tree, the bits read or written, an address of `a` bits and one control step
per access. -/
def treeLaidCube (b k a T : ℕ) : ℕ :=
  treeCube b k T + (k + T * (2 * b + 1)) + (a + 1) * (2 * T + 1)

/-- The columns of the direct route of one entry with its layout, the bound of
`entryLaid`. -/
def directLaidCube (b k a T : ℕ) : ℕ := T * (4 * (b + 1) * k + (k + b) + (a + 1) * 2)

/-- The cheaper of the two laid routes of the shared reduction of one entry. -/
def laidCube (b k a T : ℕ) : ℕ := min (treeLaidCube b k a T) (directLaidCube b k a T)

theorem laidCube_le_tree (b k a T : ℕ) : laidCube b k a T ≤ treeLaidCube b k a T :=
  min_le_left _ _

theorem laidCube_le_direct (b k a T : ℕ) : laidCube b k a T ≤ directLaidCube b k a T :=
  min_le_right _ _

/-- With its layout the cheaper route costs at most two cubes of the word rate
and twice the address width plus two per modulus of the list. -/
theorem laidCube_le_cube (b k a T : ℕ) :
    laidCube b k a T ≤ T * (2 * Bits.perCube b k + 2 * a + 2) := by
  refine (laidCube_le_direct b k a T).trans ?_
  have hk : k ≤ 4 * (b + 1) * k := Nat.le_mul_of_pos_left k (by omega)
  unfold directLaidCube
  refine Nat.mul_le_mul_left _ ?_
  unfold Bits.perCube Bits.cellCost
  omega

theorem treeLaidCube_mono (b k a : ℕ) {S T : ℕ} (h : S ≤ T) :
    treeLaidCube b k a S ≤ treeLaidCube b k a T := by
  unfold treeLaidCube
  exact Nat.add_le_add (Nat.add_le_add (treeCube_mono b k h)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) k))
    (Nat.mul_le_mul_left _ (by omega))

theorem directLaidCube_mono (b k a : ℕ) {S T : ℕ} (h : S ≤ T) :
    directLaidCube b k a S ≤ directLaidCube b k a T :=
  Nat.mul_le_mul_right _ h

theorem laidCube_mono (b k a : ℕ) {S T : ℕ} (h : S ≤ T) :
    laidCube b k a S ≤ laidCube b k a T :=
  min_le_min (treeLaidCube_mono b k a h) (directLaidCube_mono b k a h)

/-- The remainder-tree route with its layout: the words and the sign of the
entry, and for columns the tree, the bits read or written, an address of `a`
bits and one control step per access. -/
def entryTreeLaid (b k a : ℕ) (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  let t := entryResidues ps z
  (t.1, t.2.1, t.2.2 + (treeLog b k ps.length).sum + (a + 1) * (treeLog b k ps.length).length)

/-- The laid tree route returns the residues of the magnitude at the primes of
the list. -/
theorem entryTreeLaid_words (b k a : ℕ) (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (z : ℤ) :
    (entryTreeLaid b k a ps z).1 = ps.map (z.natAbs % ·) :=
  entryResidues_words ps h z

/-- The sign kept by the laid tree route is the sign of the entry. -/
theorem entryTreeLaid_sign (b k a : ℕ) (ps : List ℕ) (z : ℤ) :
    (entryTreeLaid b k a ps z).2.1 = decide (z < 0) := rfl

/-- With its layout the tree route of one entry of at most `k` magnitude bits
over at most `T` moduli of at most `2^b` bits is within `treeLaidCube`. -/
theorem entryTreeLaid_le (b k a : ℕ) (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q)
    (hp : ∀ q ∈ ps, q ≤ 2^b) (T : ℕ) (hlt : ps.length ≤ T) {z : ℤ} (hz : z.natAbs < 2^k) :
    (entryTreeLaid b k a ps z).2.2 ≤ treeLaidCube b k a T := by
  have h1 : (entryResidues ps z).2.2 ≤ treeCube b k T := entryResidues_le ps h hp hlt hz
  have h2 : (treeLog b k ps.length).sum ≤ k + T * (2 * b + 1) := by
    rw [treeLog_sum]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt) k
  have h3 : (a + 1) * (treeLog b k ps.length).length ≤ (a + 1) * (2 * T + 1) := by
    rw [treeLog_length]
    exact Nat.mul_le_mul_left _ (by omega)
  show (entryResidues ps z).2.2 + (treeLog b k ps.length).sum +
    (a + 1) * (treeLog b k ps.length).length ≤ treeLaidCube b k a T
  unfold treeLaidCube
  omega

/-- The shared reduction of one entry with the layout of both routes: the
route with the smaller laid bound, the two bounds depending on the widths and
the count of moduli alone. -/
def entrySharedLaid (b k a : ℕ) (ps : List ℕ) (z : ℤ) : List ℕ × Bool × ℕ :=
  if treeLaidCube b k a ps.length ≤ directLaidCube b k a ps.length then entryTreeLaid b k a ps z
    else entryLaid b k a ps z

/-- Both laid routes return the residues of the magnitude at the primes of the
list. -/
theorem entrySharedLaid_words (b k a : ℕ) (ps : List ℕ) (z : ℤ) (h : ∀ q ∈ ps, 0 < q)
    (hpr : ∀ q ∈ ps, q.Prime) (hb : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entrySharedLaid b k a ps z).1 = ps.map (z.natAbs % ·) := by
  rw [entrySharedLaid]
  split
  · exact entryTreeLaid_words b k a ps h z
  · exact entryLaid_words b k a ps z hpr hb hz

/-- The sign kept by the laid shared reduction is the sign of the entry. -/
theorem entrySharedLaid_sign (b k a : ℕ) (ps : List ℕ) (z : ℤ) :
    (entrySharedLaid b k a ps z).2.1 = decide (z < 0) := by
  rw [entrySharedLaid]
  split
  · exact entryTreeLaid_sign b k a ps z
  · exact entryLaid_sign b k a ps z

/-- The columns of the laid shared reduction of one entry are within the
cheaper laid cube of its list. -/
theorem entrySharedLaid_le (b k a : ℕ) (ps : List ℕ) (z : ℤ) (h : ∀ q ∈ ps, 0 < q)
    (hp : ∀ q ∈ ps, q ≤ 2^b) (hz : z.natAbs < 2^k) :
    (entrySharedLaid b k a ps z).2.2 ≤ laidCube b k a ps.length := by
  rw [entrySharedLaid]
  unfold laidCube
  split
  · next ht =>
    rw [min_eq_left ht]
    exact entryTreeLaid_le b k a ps h hp ps.length le_rfl hz
  · next hd =>
    rw [min_eq_right (le_of_lt (Nat.not_le.mp hd))]
    exact (entryLaid_columns b k a ps z).le

/-- The columns of the laid shared reduction of the stored entries of a
directed cut. -/
def cutLaidSharedColumns (b k a : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) : ℕ :=
  ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
    (entrySharedLaid b k a ps
      (numerator (support N l.toFinset r.toFinset)
        (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2

/-- The laid shared reduction of the strips of a directed cut costs at most the
cheaper laid cube per stored entry, for at most `T` primes. -/
theorem cutLaidSharedColumns_le (b k a : ℕ) (ps : List ℕ) (N : V → List V) (l r : List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) {r' : ℕ}
    (hr : ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card ≤ r')
    (hk : entryBits V r' ≤ k) :
    cutLaidSharedColumns b k a ps N l r ≤
      l.toFinset.card * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
        laidCube b k a T := by
  have hle : ∀ x : l.toFinset,
      ∀ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
      (entrySharedLaid b k a ps
        (numerator (support N l.toFinset r.toFinset)
          (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2 ≤
        laidCube b k a T := by
    intro x i
    have hz := numerator_lt_entryBits (support N l.toFinset r.toFinset)
      (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids hr x i
    exact (entrySharedLaid_le b k a ps _ h hp
      (hz.trans_le (Nat.pow_le_pow_right (by decide) hk))).trans (laidCube_mono b k a hlt)
  unfold cutLaidSharedColumns
  calc ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        (entrySharedLaid b k a ps
          (numerator (support N l.toFinset r.toFinset)
            (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids x i)).2.2
      ≤ ∑ x : l.toFinset, ∑ i : (plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids,
        laidCube b k a T :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hle x i
    _ = l.toFinset.card *
          ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card *
          laidCube b k a T := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
          Nat.cast_id]
        ring

/-- The columns of the laid shared reduction of the strips of the hierarchy of
a host to the words of the primes of a list. -/
def laidSharedColumnsOf (b k a : ℕ) (ps : List ℕ) (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    laidSharedColumnsOf b k a ps N d l + laidSharedColumnsOf b k a ps N d r +
      cutLaidSharedColumns b k a ps N l r + cutLaidSharedColumns b k a ps N r l

/-- At rank bound `r` the laid shared reduction of the strips of a hierarchy on
a list of vertices at depth `d` costs at most `r` times the length of the list
times the depth cheaper laid cubes. -/
theorem laidSharedColumnsOf_le (b k a : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    laidSharedColumnsOf b k a ps N d vs ≤ (r * vs.length * d) * laidCube b k a T := by
  induction d generalizing vs with
  | zero => simp [laidSharedColumnsOf]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds hb
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have hcut (c e : List V) (hc : (cut (host N) c.toFinset e.toFinset).rank ≤ r) :
        cutLaidSharedColumns b k a ps N c e ≤ (r * c.length) * laidCube b k a T := by
      refine (cutLaidSharedColumns_le b k a ps N c e T h hp hlt (cut_basis_le N _ _ hc) hk).trans ?_
      have hcard : c.toFinset.card ≤ c.length := c.toFinset_card_le
      have hmul : c.toFinset.card *
          ((plan (support N c.toFinset e.toFinset) (listing c.toFinset)).ids).card ≤
          c.toFinset.card * r :=
        Nat.mul_le_mul_left _ (cut_basis_le N _ _ hc)
      rw [Nat.mul_comm r c.length]
      exact (Nat.mul_le_mul_right (laidCube b k a T) hmul).trans
        (Nat.mul_le_mul_right (laidCube b k a T) (Nat.mul_le_mul_right r hcard))
    simp only [laidSharedColumnsOf]
    calc laidSharedColumnsOf b k a ps N d (left vs) + laidSharedColumnsOf b k a ps N d (right vs) +
          cutLaidSharedColumns b k a ps N (left vs) (right vs) +
          cutLaidSharedColumns b k a ps N (right vs) (left vs)
      ≤ (r * (left vs).length * d) * laidCube b k a T +
          (r * (right vs).length * d) * laidCube b k a T +
          (r * (left vs).length) * laidCube b k a T +
          (r * (right vs).length) * laidCube b k a T :=
        add_le_add (add_le_add (add_le_add (ih (left vs) hl) (ih (right vs) hr))
          (hcut _ _ hx)) (hcut _ _ hy)
      _ = (r * vs.length * (d+1)) * laidCube b k a T := by rw [← hlen]; ring

/-- By the laid direct route the laid shared reduction costs at most two cubes
of the word rate and twice the address width plus two per stored entry and per
prime of the list. -/
theorem laidSharedColumnsOf_le_cube (b k a : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    laidSharedColumnsOf b k a ps N d vs ≤
      (r * vs.length * d) * (T * (2 * Bits.perCube b k + 2 * a + 2)) :=
  (laidSharedColumnsOf_le b k a ps N T h hp hlt r hk d vs hb).trans
    (Nat.mul_le_mul_left (r * vs.length * d) (laidCube_le_cube b k a T))

/-- By the laid tree route alone the laid shared reduction costs at most `r`
times the length of the list times the depth laid tree cubes. -/
theorem laidSharedColumnsOf_le_tree (b k a : ℕ) (ps : List ℕ) (N : V → List V) (T : ℕ)
    (h : ∀ q ∈ ps, 0 < q) (hp : ∀ q ∈ ps, q ≤ 2^b) (hlt : ps.length ≤ T) (r : ℕ)
    (hk : entryBits V r ≤ k) (d : ℕ) (vs : List V) (hb : bounded (host N) r d vs) :
    laidSharedColumnsOf b k a ps N d vs ≤ (r * vs.length * d) * treeLaidCube b k a T :=
  (laidSharedColumnsOf_le b k a ps N T h hp hlt r hk d vs hb).trans
    (Nat.mul_le_mul_left (r * vs.length * d) (laidCube_le_tree b k a T))

/-! ### The words of each residue from the shared reduction -/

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

/-- At the `j`-th prime of a list of positive moduli, that prime being coprime
to the determinant of the Gram matrix of the basis of a directed cut, the
entry of the stored strip at a vertex of the source shore is the sum over the
basis of the entry words from the shared reduction at that prime times the
binary column. -/
theorem asStrip_entry_words (b k : ℕ) (ps : List ℕ) (h : ∀ q ∈ ps, 0 < q) (j : ℕ)
    (hj : j < ps.length) (hb : ps.get ⟨j, hj⟩ ≤ 2^b) [Fact (ps.get ⟨j, hj⟩).Prime]
    (N : V → List V) (s t : Finset V) (x : V) (hx : x ∈ s) (y : V)
    (hk : entryBits V ((plan (support N s t) (listing s)).ids).card ≤ k)
    (hco : (ps.get ⟨j, hj⟩).Coprime
      ((gram (support N s t) (plan (support N s t) (listing s)).ids).det).natAbs) :
    entry (asStrip (ZMod (ps.get ⟨j, hj⟩)) N s t) x y =
      ∑ i : (plan (support N s t) (listing s)).ids,
        (((entryWordAt b k ps
            ((gram (support N s t) (plan (support N s t) (listing s)).ids).det)
            (numerator (support N s t) (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i)
            j hj Fact.out).1 : ℕ) : ZMod (ps.get ⟨j, hj⟩)) *
          (binary (support N s t) i.val y : ZMod (ps.get ⟨j, hj⟩)) := by
  rw [asStrip_entry _ N s t x hx y, table_eq]
  rcases Nat.eq_zero_or_pos ((plan (support N s t) (listing s)).ids).card with h0 | hpos
  · have hu : (plan (support N s t) (listing s)).ids = ∅ := Finset.card_eq_zero.mp h0
    rw [hu]
    simp
  · have hn : ((gram (support N s t) (plan (support N s t) (listing s)).ids).det :
        ZMod (ps.get ⟨j, hj⟩)) ≠ 0 := int_cast_ne_zero Fact.out hco
    have hz (i : (plan (support N s t) (listing s)).ids) :
        (numerator (support N s t) (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i).natAbs <
          2 ^ k :=
      (numerator_lt_entryBits _ _ le_rfl _ i).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hd : ((gram (support N s t) (plan (support N s t) (listing s)).ids).det).natAbs < 2 ^ k :=
      (det_lt_entryBits _ _ hpos).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    refine sum_congr rfl fun i _ => ?_
    have hv := entryWordOf_spec b hb
      (numerator (support N s t) (plan (support N s t) (listing s)).ids ⟨x, hx⟩ i)
      ((gram (support N s t) (plan (support N s t) (listing s)).ids).det)
      (residueAt b k ps _ j)
      ((inverseWord b k _ Fact.out
        ((gram (support N s t) (plan (support N s t) (listing s)).ids).det)).1)
      (by rw [residueAt_eq b k ps h _ j hj Fact.out hb (hz i), ZMod.val_natCast])
      (congrArg Prod.fst (inverseWord_spec b k _ hb _ hd hn))
    simp only [entryWordAt]
    rw [hv, ZMod.natCast_zmod_val]

/-! ### The columns of the words of each residue -/

/-- The columns of the words of the strips of one directed cut at a prime of
the list at most `2^b`: per stored entry at most two products, the negation of
a negative entry and the product by the reciprocal of the determinant, and for
a nonempty basis the reduction of the determinant and its reciprocal. -/
def cutStripColumns (b k : ℕ) (N : V → List V) (l r : List V) : ℕ :=
  let d := ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card
  l.length * d * (2 * Bits.productCost b) +
    (if d = 0 then 0 else 4*(b+1)*k + 2*b*Bits.productCost b)

/-- The words of one directed cut at a prime cost at most one cube of the word
rate per stored entry. -/
theorem cutStripColumns_le (b k : ℕ) (N : V → List V) (l r : List V) :
    cutStripColumns b k N l r ≤
      (l.length * ((plan (support N l.toFinset r.toFinset) (listing l.toFinset)).ids).card) *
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
    calc l.length * d * (2 * Bits.productCost b) + (4*(b+1)*k + 2*b*Bits.productCost b)
        ≤ l.length * d * (2 * Bits.productCost b) +
          l.length * d * (4*(b+1)*k + 2*b*Bits.productCost b) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hld) _
      _ = l.length * d * (4*(b+1)*k + (2*b+2) * Bits.productCost b) := by ring
      _ ≤ l.length * d * Bits.perCube b k := by
        refine Nat.mul_le_mul_left _ ?_
        have e : (2*b+2) * Bits.productCost b = (2*b+1) * Bits.productCost b +
            Bits.productCost b := by ring
        unfold Bits.perCube Bits.cellCost
        omega
      _ = (l.length * d) * Bits.perCube b k := by ring

/-- The columns of the words of the strips of the hierarchy of a host at a
prime of the list. -/
def stripColumns (b k : ℕ) (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    stripColumns b k N d (left vs) + stripColumns b k N d (right vs) +
      cutStripColumns b k N (left vs) (right vs) + cutStripColumns b k N (right vs) (left vs)

/-- At rank bound `r`, the words of the strips of a hierarchy on a list of
vertices at depth `d` cost at most one cube of the word rate per stored entry,
`r` times the length of the list times the depth. -/
theorem stripColumns_le (b k : ℕ) (N : V → List V) (r : ℕ) (d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) :
    stripColumns b k N d vs ≤ Bits.perCube b k * (r * vs.length * d) := by
  induction d generalizing vs with
  | zero => simp [stripColumns]
  | succ d ih =>
    obtain ⟨hx, hy, hl, hr⟩ := split_bounds h
    have hlen : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have hcut (a c : List V) (hc : (cut (host N) a.toFinset c.toFinset).rank ≤ r) :
        cutStripColumns b k N a c ≤ Bits.perCube b k * (r * a.length) := by
      calc cutStripColumns b k N a c
          ≤ (a.length *
            ((plan (support N a.toFinset c.toFinset) (listing a.toFinset)).ids).card) *
            Bits.perCube b k := cutStripColumns_le b k N a c
        _ = Bits.perCube b k *
            (a.length * ((plan (support N a.toFinset c.toFinset) (listing a.toFinset)).ids).card) := by
          ring
        _ ≤ Bits.perCube b k * (r * a.length) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (cut_basis_le N _ _ hc)
    simp only [stripColumns]
    calc stripColumns b k N d (left vs) + stripColumns b k N d (right vs) +
          cutStripColumns b k N (left vs) (right vs) + cutStripColumns b k N (right vs) (left vs)
      ≤ Bits.perCube b k * (r * (left vs).length * d) +
          Bits.perCube b k * (r * (right vs).length * d) +
          Bits.perCube b k * (r * (left vs).length) +
          Bits.perCube b k * (r * (right vs).length) :=
          add_le_add (add_le_add (add_le_add (ih (left vs) hl) (ih (right vs) hr))
            (hcut _ _ hx)) (hcut _ _ hy)
      _ = Bits.perCube b k * (r * vs.length * (d+1)) := by rw [← hlen]; ring

end DyadicRank.Sparse
