import MathProofs.PrescribedCDC.TailBatch
import MathProofs.PrescribedCDC.TailMove
import MathProofs.PrescribedCDC.TailMatch
import MathProofs.PrescribedCDC.TailVerify

/-!
# What one passing chunk says about one slot

Given the data facts that the kernel checks once, a passing chunk makes
every slot of its window range either full, or equal to a live witness
moved by its relabelling, with every joined bound at most the moved
bound of the witness. Everything is still stated with fields and bits;
the rows of the register appear only later.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

set_option exponentiation.threshold 10000

/-! ## Lists by recursors -/

theorem nth_eq {α : Type} (d : α) : ∀ (n : ℕ) (l : List α), nth d n l = l.getD n d
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | n+1, [] => by
    change nth d n [] = _
    rw [nth_eq d n []]
    simp
  | n+1, _ :: l => by
    change nth d n l = _
    rw [nth_eq d n l]
    rfl

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change Nat.add (len l) 1 = _
    rw [add_eq', ih, List.length_cons]

theorem takeR_eq {α : Type} : ∀ (n : ℕ) (l : List α), takeR n l = l.take n
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, x :: l => by
    change x :: takeR n l = _
    rw [takeR_eq n l]
    rfl

theorem flatten_cons (L : Left) (Ls : List Left) : flatten (L :: Ls) = L.chunks ++ flatten Ls := by
  change List.rec (motive := fun _ => List Chunk) (flatten Ls) (fun c _ cs => c :: cs) L.chunks = _
  induction L.chunks with
  | nil => rfl
  | cons c cs ih =>
    change c :: _ = _
    rw [ih]
    rfl

theorem mem_flatten {c : Chunk} : ∀ {Ls : List Left}, c ∈ flatten Ls ↔ ∃ L ∈ Ls, c ∈ L.chunks
  | [] => by simp [flatten]
  | L :: Ls => by
    rw [flatten_cons, List.mem_append, mem_flatten]
    simp

theorem allBelow_iff {n : ℕ} {p : ℕ → Bool} : allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) false (allBelow n p) (p n) = true ↔ _
    cases hp : p n
    · simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨n, by omega, by simp [hp]⟩
    · change allBelow n p = true ↔ _
      rw [ih]
      constructor
      · intro h i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h i hi
        · exact hp
      · exact fun h i hi => h i (by omega)

/-! ## Batches of chunks -/

theorem checkUpTo_all : ∀ {n : ℕ} {l : List Chunk}, checkUpTo n l = true → l.length ≤ n →
    ∀ c ∈ l, check c = true
  | _, [], _, _ => by simp
  | 0, _ :: _, _, hl => by simp at hl
  | n+1, c :: t, h, hl => by
    change Bool.rec (motive := fun _ => Bool) false (checkUpTo n t) (check c) = true at h
    cases hc : check c
    · rw [hc] at h
      exact absurd h Bool.false_ne_true
    · rw [hc] at h
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · exact checkUpTo_all h (by simp at hl; omega) c' hc'

theorem checks_of_batch {n : ℕ} (h : batch 0 n = true) (hn : chunks.length ≤ n) :
    ∀ c ∈ chunks, check c = true :=
  checkUpTo_all h hn

/-! ## Fields, packs and the cover -/

theorem field_eq (q : ℕ) : field q = (blocks.getD (q / 256) 0 >>> (352 * (q % 256))) % 2 ^ 352 := by
  unfold field
  rw [nth_eq]
  rfl

theorem field_lt (q : ℕ) : field q < 2 ^ 352 := by
  rw [field_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_cons (w : ℕ) (ws : List ℕ) : pack (w :: ws) = field w ||| pack ws <<< 352 := rfl

/-- Field `k` of a pack is the field of witness `k`. -/
theorem pack_testBit : ∀ (ws : List ℕ) {k i : ℕ}, k < ws.length → i < 352 →
    (pack ws).testBit (352*k + i) = (field (ws.getD k 0)).testBit i
  | [], _, _, hk, _ => by simp at hk
  | w :: ws, k, i, hk, hi => by
    rw [pack_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    | succ k =>
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (field_lt w) (Nat.pow_le_pow_right (by decide)
        (by omega))), Bool.false_or, decide_eq_true (by omega), Bool.true_and,
        show 352 * (k+1) + i - 352 = 352 * k + i by omega, List.getD_cons_succ,
        pack_testBit ws (by simpa using hk) hi]

theorem cover_testBit {all : ℕ} {ts : List Byte} {qs : List Quad} {s : ℕ} :
    ∀ {runs : List Run}, (cover all ts qs runs).testBit s = true → ∃ r ∈ runs, r.lane < 120 ∧
      (runCover all ts qs r.ws (move (laneAt r.lane) (stripe (len r.ws)) (pack r.ws))).testBit s = true
  | [], h => by simp [cover] at h
  | r :: runs, h => by
    change (Nat.lor (Bool.rec (motive := fun _ => ℕ) 0
      (runCover all ts qs r.ws (move (laneAt r.lane) (stripe (len r.ws)) (pack r.ws)))
      (Nat.blt r.lane 120)) (cover all ts qs runs)).testBit s = true at h
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hl : Nat.blt r.lane 120
      · rw [hl] at h
        simp at h
      · rw [hl] at h
        exact ⟨r, List.mem_cons_self .., by simpa using hl, h⟩
    · obtain ⟨r', hr', hl', h'⟩ := cover_testBit h
      exact ⟨r', List.mem_cons_of_mem _ hr', hl', h'⟩

/-! ## The data facts -/

theorem Grid.at_eq (g : Grid) {z : ℕ} (hz : z < 256) : g.at z = g.get z := by
  interval_cases z <;> rfl

/-- What the kernel checks once about the transposed data. -/
structure Facts : Prop where
  cols : colsOk = true
  thin_size : thin.length ≤ 4096
  points : ∀ y < 256, pointEntryOk y = true
  caps : ∀ j < 96, capEntryOk j = true
  cap_len : capGrid.length = 96
  sized : lanesSized = true

theorem laneAt_eq (f : ℕ) : laneAt f = lanes.getD f default := by
  cases f with
  | zero => exact nth_eq default 0 lanes
  | succ n => exact nth_eq default (n+1) lanes

theorem Facts.lane_sized (F : Facts) {f : ℕ} (hf : f < 120) : (laneAt f).Sized := by
  have h := (allBelow_iff.mp F.sized) f hf
  unfold laneSized at h
  simp only [Bool.and_eq_true, beq_eq', decide_eq_true_eq, allBelow_iff, blt_eq', len_eq,
    nth_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem column_testBit {P i j : ℕ} (hj : j < 256) : (column P i).testBit (352 * j) = P.testBit (352 * j + i) := by
  unfold column
  rw [land_eq, shiftRight_eq', Nat.testBit_and, Nat.testBit_shiftRight, stripe_testBit,
    decide_eq_true (by omega), Bool.and_true, Nat.add_comm]

theorem spread352_testBit {x j : ℕ} (hx : x < 2 ^ 256) (hj : j < 256) :
    (spread352 x).testBit (352 * j) = x.testBit j := by
  unfold spread352
  rw [land_eq, mul_eq', geom_eq (by decide), Nat.testBit_and, rep_testBit (lt_of_lt_of_le hx
    (Nat.pow_le_pow_right (by decide) (by decide))), stripe_testBit, decide_eq_true (by omega),
    decide_eq_true (by omega), Bool.true_and, Bool.and_true,
    show 352 * j % 351 = j by omega]

/-- Column `i` holds bit `i` of every thin field. -/
theorem Facts.colAt_testBit (F : Facts) {i t : ℕ} (hi : i < 352) (ht : t < thin.length) :
    (colAt i).testBit t = (field (thin.getD t 0)).testBit i := by
  have hk : t / 256 < 16 := by have := F.thin_size; omega
  have hp := (allBelow_iff.mp F.cols) (t / 256) hk
  unfold pieceOk at hp
  have h := (allBelow_iff.mp hp) i hi
  rw [beq_eq', decide_eq_true_eq] at h
  have e : (column (piece (t / 256)) i).testBit (352 * (t % 256)) =
      (spread352 (Nat.mod (Nat.shiftRight (colAt i) (Nat.mul 256 (t / 256))) (Nat.pow 2 256))).testBit
        (352 * (t % 256)) := by rw [h]
  rw [column_testBit (Nat.mod_lt _ (by decide)), spread352_testBit (by
      rw [mod_eq', pow_eq']; exact Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (by decide)),
    mod_eq', pow_eq', shiftRight_eq', mul_eq', Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.testBit_shiftRight,
    Nat.div_add_mod] at e
  unfold piece at e
  rw [mul_eq', pack_testBit _ (by rw [takeR_eq, dropR_eq, List.length_take, List.length_drop]; omega) hi,
    takeR_eq, dropR_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)),
    List.getElem?_drop, Nat.div_add_mod, ← List.getD_eq_getElem?_getD] at e
  exact e.symm

theorem mod4096_lt (x : ℕ) : Nat.mod x (Nat.pow 2 4096) < 2 ^ 7616 := by
  rw [mod_eq', pow_eq']
  have h1 : x % 2 ^ 4096 < 2 ^ 4096 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (2 : ℕ) ^ 4096 ≤ 2 ^ 7616 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

theorem spreadCol_low (x p : ℕ) (h : (spreadCol x).testBit p = true) : p % 7680 < 64 := by
  unfold spreadCol at h
  exact spread_low (le_refl 64) (mod4096_lt x) h

theorem spreadCol_testBit {x B r : ℕ} (hB : B < 64) (hr : r < 64) :
    (spreadCol x).testBit (7680 * B + r) = x.testBit (64 * B + r) := by
  unfold spreadCol
  rw [spread_testBit (le_refl 64) (mod4096_lt x), decide_eq_true (by omega), Bool.true_and,
    mod_eq', pow_eq', Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
  congr 1
  omega

theorem Facts.pointGrid_testBit (F : Facts) {y B e r : ℕ} (hy : y < 256) (hB : B < 64) (he : e < 120)
    (hr : r < 64) : (pointGrid.get y).testBit (7680 * B + 64 * e + r) =
      (Grid.at pointCols (moveIndex (laneAt e) (stem y))).testBit (64 * B + r) := by
  have h := F.points y hy
  unfold pointEntryOk at h
  rw [beq_eq', decide_eq_true_eq, Grid.at_eq _ hy] at h
  rw [h, lanesFrom_testBit (fun f p hp => spreadCol_low _ p hp) he hr, spreadCol_testBit hB hr]

theorem Facts.capGrid_testBit (F : Facts) {j B e r : ℕ} (hj : j < 96) (hB : B < 64) (he : e < 120)
    (hr : r < 64) : (capGrid.getD j 0).testBit (7680 * B + 64 * e + r) =
      (capCols.getD (3 * (laneAt e).mus.getD (j / 3) 0 + j % 3) 0).testBit (64 * B + r) := by
  have h := F.caps j hj
  unfold capEntryOk at h
  rw [beq_eq', decide_eq_true_eq, nth_eq] at h
  rw [h, lanesFrom_testBit (fun f p hp => spreadCol_low _ p hp) he hr, spreadCol_testBit hB hr,
    nth_eq, add_eq', mul_eq', nth_eq, div_eq', mod_eq']

/-! ## Slots of a window -/

/-- The right operand of slot `p` of a window starting at block `b0`. -/
def slotRight (b0 p : ℕ) : ℕ := 64 * (b0 + p / 7680) + p % 64

/-- The relative order of slot `p`. -/
def slotLane (p : ℕ) : ℕ := p % 7680 / 64

theorem slotLane_lt (p : ℕ) : slotLane p < 120 := by unfold slotLane; omega

theorem window_slot {b0 nb p : ℕ} (hp : p / 7680 < nb) (h : b0 + nb ≤ 64) :
    7680 * b0 + p = 7680 * (b0 + p / 7680) + 64 * slotLane p + p % 64 ∧ b0 + p / 7680 < 64 := by
  unfold slotLane
  omega

theorem Facts.window_point (F : Facts) {b0 nb p y : ℕ} (hp : p / 7680 < nb) (h : b0 + nb ≤ 64)
    (hy : y < 256) : ((Grid.map (win b0 nb) pointGrid).get y).testBit p =
      (Grid.at pointCols (moveIndex (laneAt (slotLane p)) (stem y))).testBit (slotRight b0 p) := by
  obtain ⟨e, hB⟩ := window_slot hp h
  rw [Grid.map_get _ _ hy, win_testBit, decide_eq_true (by omega), Bool.true_and, e,
    F.pointGrid_testBit hy hB (slotLane_lt p) (Nat.mod_lt _ (by decide))]
  rfl

theorem Facts.window_cap (F : Facts) {b0 nb p j : ℕ} (hp : p / 7680 < nb) (h : b0 + nb ≤ 64)
    (hj : j < 96) : (win b0 nb (capGrid.getD j 0)).testBit p =
      (capCols.getD (3 * (laneAt (slotLane p)).mus.getD (j / 3) 0 + j % 3) 0).testBit
        (slotRight b0 p) := by
  obtain ⟨e, hB⟩ := window_slot hp h
  rw [win_testBit, decide_eq_true (by omega), Bool.true_and, e,
    F.capGrid_testBit hj hB (slotLane_lt p) (Nat.mod_lt _ (by decide))]
  rfl

/-! ## Products -/

theorem mate_lt {z : ℕ} (hz : z < 256) : z ^^^ (z >>> 4) < 256 := by
  rw [mate_index z hz]
  have := xor_lt16 (Nat.mod_lt z (by decide : 16 > 0)) (show z / 16 < 16 by omega)
  omega

/-- An entry of a product: some point of the left field, translated, meets a
moved point of the right operand, in either orientation. -/
theorem products_testBit {c : Chunk} {fa z p : ℕ} (hz : z < 256) :
    ((products c fa).get z).testBit p = true ↔ ∃ i < 256, (fa &&& c.pm).testBit i = true ∧
      (((Grid.map (win c.b0 c.nb) pointGrid).get (z ^^^ (16 * (i % 16) + i / 16))).testBit p = true ∨
       ((Grid.map (win c.b0 c.nb) pointGrid).get ((z ^^^ (z >>> 4)) ^^^ (16 * (i % 16) + i / 16))).testBit
          p = true) := by
  have hks : ∀ k ∈ keys (Nat.land fa c.pm), k < 256 := by
    intro k hk
    obtain ⟨i, hi, _, rfl⟩ := mem_keys.mp hk
    exact key_lt hi
  have zero : ∀ x < 256, (Grid.zero.get x).testBit p = false := by
    intro x hx
    unfold Grid.get
    have hu : x / 16 < 16 := by omega
    have hv : x % 16 < 16 := Nat.mod_lt _ (by decide)
    generalize x / 16 = u at hu
    generalize x % 16 = v at hv
    have r : Grid.zero.row u = Strip.zero := by interval_cases u <;> rfl
    have s : Strip.zero.get v = 0 := by interval_cases v <;> rfl
    rw [r, s, Nat.zero_testBit]
  unfold products
  rw [Grid.mate_get _ hz, Nat.testBit_or, Bool.or_eq_true, sweep_testBit _ _ hks _ hz,
    sweep_testBit _ _ hks _ (mate_lt hz), zero _ hz, zero _ (mate_lt hz)]
  simp only [Bool.false_eq_true, false_or, mem_keys, land_eq]
  constructor
  · rintro (⟨k, ⟨i, hi, hb, rfl⟩, h⟩ | ⟨k, ⟨i, hi, hb, rfl⟩, h⟩)
    · exact ⟨i, hi, hb, .inl h⟩
    · exact ⟨i, hi, hb, .inr h⟩
  · rintro ⟨i, hi, hb, h | h⟩
    · exact .inl ⟨_, ⟨i, hi, hb, rfl⟩, h⟩
    · exact .inr ⟨_, ⟨i, hi, hb, rfl⟩, h⟩

/-! ## A passing chunk -/

/-- The bound of mask `m` stored in three bits of `x`. -/
def capBits (x m : ℕ) : ℕ := (x >>> (3 * m)) % 8

/-- The bound of mask `m` of the right operand in slot `p`. -/
noncomputable def rightCap (c : Chunk) (m p : ℕ) : ℕ :=
  planeVal (win c.b0 c.nb (capGrid.getD (3*m) 0)) (win c.b0 c.nb (capGrid.getD (3*m+1) 0))
    (win c.b0 c.nb (capGrid.getD (3*m+2) 0)) p

/-- The moved fields of the witnesses of a run. -/
noncomputable def moved (r : Run) : ℕ := move (laneAt r.lane) (stripe r.ws.length) (pack r.ws)

theorem check_eq (c : Chunk) : check c =
    (decide (64 * c.b0 ≤ c.lo) && decide (c.lo < c.hi) && decide (c.hi ≤ 64 * (c.b0 + c.nb)) &&
      decide (c.b0 + c.nb ≤ 64) &&
      Bool.rec (motive := fun _ => Bool)
        (Nat.beq (Nat.land (rel c.b0 c.nb c.lo c.hi)
          (Grid.meet (2 ^ (7680 * c.nb) - 1) (products c (field (thin.getD c.left 0)))))
          (rel c.b0 c.nb c.lo c.hi))
        (exactOk c (field (thin.getD c.left 0)) (2 ^ (7680 * c.nb) - 1)
          (products c (field (thin.getD c.left 0))) (rel c.b0 c.nb c.lo c.hi)
          (Grid.meet (2 ^ (7680 * c.nb) - 1) (products c (field (thin.getD c.left 0)))))
        c.exact) := by
  unfold check
  rw [nth_eq, ble_eq', blt_eq', ble_eq', ble_eq']
  rfl

theorem quads_get {c : Chunk} {all fa m : ℕ} (F : Facts) (hm : m < 32) :
    (quads c all fa)[m]? = some (quadOf
      (fiveOf all (win c.b0 c.nb (capGrid.getD (3*m) 0)) (win c.b0 c.nb (capGrid.getD (3*m+1) 0))
        (win c.b0 c.nb (capGrid.getD (3*m+2) 0)) (capBits (fa >>> 256) m))
      (fiveOf all (win c.b0 c.nb (capGrid.getD (3*(31-m)) 0))
        (win c.b0 c.nb (capGrid.getD (3*(31-m)+1) 0))
        (win c.b0 c.nb (capGrid.getD (3*(31-m)+2) 0)) (capBits (fa >>> 256) (31-m)))) := by
  have len : (capGrid.map (win c.b0 c.nb)).length = 96 := by rw [List.length_map, F.cap_len]
  have flen : (fives all (capGrid.map (win c.b0 c.nb)) (fa >>> 256)).length = 32 := by
    rw [fives_length, len]
  have get (j : ℕ) (hj : j < 32) := fives_get all (capGrid.map (win c.b0 c.nb)) (fa >>> 256) j
    (by rw [len]; omega)
  have gd (j : ℕ) (hj : j < 96) : (capGrid.map (win c.b0 c.nb)).getD j 0 =
      win c.b0 c.nb (capGrid.getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [F.cap_len]; omega)]
    rfl
  unfold quads
  simp only [shiftRight_eq']
  rw [List.getElem?_zipWith, get m hm, List.getElem?_reverse (by rw [flen]; omega), flen,
    show 32 - 1 - m = 31 - m by omega, get (31 - m) (by omega), gd _ (by omega), gd _ (by omega),
    gd _ (by omega), gd _ (by omega), gd _ (by omega), gd _ (by omega)]
  rfl

/-- One slot of a passing chunk is full, or a witness covers it. -/
theorem Facts.check_slot (F : Facts) {c : Chunk} (h : check c = true) {p : ℕ}
    (hp : (rel c.b0 c.nb c.lo c.hi).testBit p = true) :
    c.lo ≤ slotRight c.b0 p ∧ slotRight c.b0 p < c.hi ∧ p / 7680 < c.nb ∧ c.b0 + c.nb ≤ 64 ∧
    ((∀ z < 256, ((products c (field (thin.getD c.left 0))).get z).testBit p = true) ∨
     (c.pm = 2 ^ 256 - 1 ∧ ∃ r ∈ c.runs, r.lane < 120 ∧ ∃ k < r.ws.length, live (r.ws.getD k 0) = true ∧
      (∀ z < 256, ((products c (field (thin.getD c.left 0))).get z).testBit p =
        (moved r).testBit (352 * k + z)) ∧
      ∀ m < 32, min 4 (min (capBits (field (thin.getD c.left 0) >>> 256) m + rightCap c m p)
        (1 + (capBits (field (thin.getD c.left 0) >>> 256) (31 - m) + rightCap c (31 - m) p))) ≤
          capBits (moved r >>> (352 * k + 256)) m)) := by
  rw [check_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hnb : c.nb ≤ 64 := by omega
  rw [rel_testBit _ _ hnb, decide_eq_true_eq] at hp
  obtain ⟨hB, hlo, hhi⟩ := hp
  refine ⟨hlo, hhi, hB, h4, ?_⟩
  have hall : (2 ^ (7680 * c.nb) - 1).testBit p = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have hR : (rel c.b0 c.nb c.lo c.hi).testBit p = true := by
    rw [rel_testBit _ _ hnb]
    exact decide_eq_true ⟨hB, hlo, hhi⟩
  generalize hfa : field (thin.getD c.left 0) = fa at *
  generalize hJ : products c fa = J at *
  generalize hR' : rel c.b0 c.nb c.lo c.hi = R at *
  generalize hall' : 2 ^ (7680 * c.nb) - 1 = all at *
  have full : (Grid.meet all J).testBit p = true → ∀ z < 256, (J.get z).testBit p = true :=
    fun hF => ((Grid.meet_testBit all J p).mp hF).2
  cases hx : c.exact
  · rw [hx] at h5
    change Nat.beq (Nat.land R (Grid.meet all J)) R = true at h5
    rw [beq_eq', decide_eq_true_eq, land_eq] at h5
    have := congrArg (fun x => x.testBit p) h5
    simp only [Nat.testBit_and, hR] at this
    exact .inl (full this)
  · rw [hx] at h5
    unfold exactOk at h5
    simp only [Bool.and_eq_true, beq_eq', decide_eq_true_eq, xor_eq, land_eq] at h5
    obtain ⟨hpm, hcov⟩ := h5
    by_cases hF : (Grid.meet all J).testBit p = true
    · exact .inl (full hF)
    · right
      refine ⟨hpm, ?_⟩
      have hNF : (R ^^^ (R &&& Grid.meet all J)).testBit p = true := by
        rw [Nat.testBit_xor, Nat.testBit_and, hR, Bool.eq_false_iff.mpr hF]
        rfl
      have hc := congrArg (fun x => x.testBit p) hcov
      simp only [Nat.testBit_and, hNF, Bool.true_and] at hc
      obtain ⟨r, hr, hlane, hrc⟩ := cover_testBit hc
      rw [len_eq] at hrc
      obtain ⟨k, hk, hlive, hmatch, hex⟩ := runCover_testBit hrc
      refine ⟨r, hr, hlane, k, hk, hlive, ?_, ?_⟩
      · intro z hz
        have := ((match_testBit (fun _ _ _ => hall) _).mp hmatch).2 z hz
        rw [this, Nat.testBit_mod_two_pow, decide_eq_true hz, Bool.true_and,
          Nat.testBit_shiftRight]
        rfl
      · intro m hm
        have hq := quads_get (c := c) (all := all) (fa := fa) F hm
        have hsel := excess_false hex hq
        have cap_eq : ((((move (laneAt r.lane) (stripe r.ws.length) (pack r.ws) >>> (352 * k)) >>>
            256) % 2 ^ 96) >>> (3 * m)) % 8 = capBits (moved r >>> (352 * k + 256)) m := by
          unfold capBits moved
          rw [show (8:ℕ) = 2 ^ 3 by rfl]
          apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          by_cases hi : i < 3
          · simp only [hi, decide_true, Bool.true_and, show 3 * m + i < 96 by omega]
            congr 1
            ring
          · simp [hi]
        rw [cap_eq] at hsel
        refine joined_le (fun j hj => ?_) (fun j hj => ?_) hsel
        · rw [fiveOf_get hall hj]
          rfl
        · rw [fiveOf_get hall hj]
          rfl

end MarkedTreeCut.FivePalette.Register.Tail
