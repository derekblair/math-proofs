import Mathproofs.Combinatorics.HammingBurningCertificates

/-!
# Exact box counts by a packed big-integer dynamic program

Let `step : α → Digit → Vec 4` bump four match counters by `0` or `1`. Then
`mass step (inBox c) ks 0` counts the ternary words of length `ks.length` whose four
counters end inside the box `v i ≤ c i`. This file evaluates that count with a single
natural number, updated once per column, so the kernel's GMP arithmetic does the work.

* A list `R` of counter vectors is packed as `pack β c R = Σ_{v ∈ R} B ^ addr c v`, with
  `B = 2^β`. `addr` is the mixed-radix address with radix `c i + 2` in coordinates 1–3.
* One column (`pstep`) multiplies the packed number by `colMult`, which shifts it by the
  three bump addresses and adds the copies. A vector that leaves the box lands on the
  spare value `c i + 1` of some coordinate, and a bitwise `&&&` with `mask β c` deletes it
  (`land_mask`).
* The final count is the digit sum, read off as the residue modulo `B - 1`.

`prun_mass` is the semantic statement. It assumes `3 ^ ks.length < B - 1` and that
`boxAddrs c` has no duplicates. The kernel checks the latter once per box, on the
equal list `boxIdx c`, via `nodup_of_increasing`.
-/

namespace PackedBox
open TernaryCover PackedFastFour HammingCover

/-! ## Base-`2^β` digits -/

theorem pow_base (β p : Nat) : (2^β)^p = 2^(β*p) := (Nat.pow_mul 2 β p).symm

/-- Two numbers with the same base-`2^β` digits are equal. -/
theorem eq_of_digits {β : Nat} (hβ : 0 < β) {x y : Nat}
    (h : ∀ p, x / 2^(β*p) % 2^β = y / 2^(β*p) % 2^β) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : i % β + β * (i / β) = i := by
    have := Nat.div_add_mod i β
    omega
  have key (z : Nat) : z.testBit i = (z / 2^(β*(i/β)) % 2^β).testBit (i % β) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hi]
    simp [Nat.mod_lt i hβ]
  rw [key x, key y, h]

/-- Digits of a bitwise conjunction are conjunctions of digits. -/
theorem digit_and (β p x y : Nat) :
    (x &&& y) / 2^(β*p) % 2^β = (x / 2^(β*p) % 2^β) &&& (y / 2^(β*p) % 2^β) := by
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- Digits of `sumPow` are multiplicities, as long as every multiplicity is below the base. -/
theorem digit_sumPow (β p : Nat) (xs : List Nat) (h : ∀ k, xs.count k < 2^β) :
    sumPow (2^β) xs / 2^(β*p) % 2^β = xs.count p := by
  rw [← pow_base]
  exact digit_sumPow_cap _ _ (Nat.two_pow_pos β) h p

theorem sumPow_flatten_replicate (b k : Nat) (xs : List Nat) :
    sumPow b (List.replicate k xs).flatten = k * sumPow b xs := by
  induction k with
  | zero => simp [sumPow]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, sumPow_append, ih, Nat.succ_mul, Nat.add_comm]

theorem count_flatten_replicate (k p : Nat) (xs : List Nat) :
    (List.replicate k xs).flatten.count p = k * xs.count p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul,
      Nat.add_comm]

theorem sumPow_map {α : Type} (b : Nat) (f : α → Nat) (xs : List α) :
    sumPow b (xs.map f) = (xs.map fun x => b^(f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumPow, ih]

theorem sumPow_flatMap {α : Type} (b : Nat) (f : α → List Nat) (xs : List α) :
    sumPow b (xs.flatMap f) = (xs.map fun x => sumPow b (f x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sumPow_append, ih]

/-- Modulo `b - 1` every power of `b` is `1`, so `sumPow` reduces to a length. -/
theorem sumPow_mod_pred (b : Nat) (hb : 2 ≤ b) (xs : List Nat) :
    sumPow b xs % (b - 1) = xs.length % (b - 1) := by
  have hbase : b % (b - 1) = 1 % (b - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_comm, Nat.add_mod_right]
  have hpow (x : Nat) : b^x % (b - 1) = 1 % (b - 1) := by
    rw [Nat.pow_mod, hbase, ← Nat.pow_mod, Nat.one_pow]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (b^x + sumPow b xs) % (b - 1) = (xs.length + 1) % (b - 1)
    rw [Nat.add_mod, hpow, ih, ← Nat.add_mod, Nat.add_comm]

/-! ## Addresses -/

/-- Mixed-radix address of a counter vector; coordinate `i ≥ 1` has radix `c i + 2`. -/
def addr (c v : Vec 4) : Nat :=
  ((v 0 * (c 1 + 2) + v 1) * (c 2 + 2) + v 2) * (c 3 + 2) + v 3

/-- The address of `v4 i j k l`, computed directly from the indices. -/
def addrIdx (c : Vec 4) (i j k l : Nat) : Nat :=
  ((i * (c 1 + 2) + j) * (c 2 + 2) + k) * (c 3 + 2) + l

theorem addr_v4 (c : Vec 4) (i j k l : Nat) : addr c (v4 i j k l) = addrIdx c i j k l := rfl

theorem addr_plus (c v u : Vec 4) : addr c (plus v u) = addr c v + addr c u := by
  simp only [addr, plus, Nat.add_mul]
  omega

/-- The box of accepted counter vectors. -/
def inBox (c v : Vec 4) : Bool :=
  decide (v 0 ≤ c 0 ∧ v 1 ≤ c 1 ∧ v 2 ≤ c 2 ∧ v 3 ≤ c 3)

theorem inBox_iff (c v : Vec 4) : inBox c v = true ↔ ∀ i, v i ≤ c i := by
  simp only [inBox, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    exact Fin.cases h0 (fun i => Fin.cases h1 (fun i => Fin.cases h2
      (fun i => Fin.cases h3 (fun j => Fin.elim0 j) i) i) i) i
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

/-- At most one step above the box in every coordinate. -/
def Near (c v : Vec 4) : Prop := ∀ i, v i ≤ c i + 1

theorem near_of_inBox {c v : Vec 4} (h : inBox c v = true) : Near c v := fun i => by
  have := (inBox_iff c v).mp h i
  omega

theorem radix_split {R a b x y : Nat} (ha : a < R) (hb : b < R)
    (h : x * R + a = y * R + b) : x = y ∧ a = b := by
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have e1 : (x * R + a) % R = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have e2 : (y * R + b) % R = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e3 : (x * R + a) / R = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt ha, Nat.zero_add]
  have e4 : (y * R + b) / R = y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hb, Nat.zero_add]
  exact ⟨e3.symm.trans ((congrArg (· / R) h).trans e4),
    e1.symm.trans ((congrArg (· % R) h).trans e2)⟩

/-- Addresses are injective one step above the box. -/
theorem addr_inj {c v w : Vec 4} (hv : Near c v) (hw : Near c w)
    (h : addr c v = addr c w) : v = w := by
  unfold addr at h
  have l (i : Fin 4) (u : Vec 4) (hu : Near c u) : u i < c i + 2 := by
    have := hu i
    omega
  obtain ⟨h', h3⟩ := radix_split (l 3 v hv) (l 3 w hw) h
  obtain ⟨h'', h2⟩ := radix_split (l 2 v hv) (l 2 w hw) h'
  obtain ⟨h0, h1⟩ := radix_split (l 1 v hv) (l 1 w hw) h''
  funext i
  exact Fin.cases h0 (fun i => Fin.cases h1 (fun i => Fin.cases h2
    (fun i => Fin.cases h3 (fun j => Fin.elim0 j) i) i) i) i

/-! ## The box mask -/

/-- The box, listed in lexicographic order. -/
def boxVecs (c : Vec 4) : List (Vec 4) :=
  (List.range (c 0 + 1)).flatMap fun i => (List.range (c 1 + 1)).flatMap fun j =>
    (List.range (c 2 + 1)).flatMap fun k => (List.range (c 3 + 1)).map fun l => v4 i j k l

/-- Addresses of the box, in the same order. -/
def boxAddrs (c : Vec 4) : List Nat := (boxVecs c).map (addr c)

theorem mem_boxVecs (c v : Vec 4) : v ∈ boxVecs c ↔ inBox c v = true := by
  rw [inBox_iff]
  simp only [boxVecs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, l, hl, rfl⟩ t
    exact Fin.cases (show i ≤ c 0 by omega) (fun t => Fin.cases (show j ≤ c 1 by omega)
      (fun t => Fin.cases (show k ≤ c 2 by omega)
        (fun t => Fin.cases (show l ≤ c 3 by omega) (fun z => Fin.elim0 z) t) t) t) t
  · intro h
    refine ⟨v 0, by have := h 0; omega, v 1, by have := h 1; omega,
      v 2, by have := h 2; omega, v 3, by have := h 3; omega, ?_⟩
    funext t
    exact Fin.cases rfl (fun t => Fin.cases rfl (fun t => Fin.cases rfl
      (fun t => Fin.cases rfl (fun z => Fin.elim0 z) t) t) t) t

theorem addr_mem_boxAddrs {c v : Vec 4} (hv : Near c v) :
    addr c v ∈ boxAddrs c ↔ inBox c v = true := by
  unfold boxAddrs
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, hae⟩
    have heb := (mem_boxVecs c e).mp he
    rw [← addr_inj (near_of_inBox heb) hv hae]
    exact heb
  · intro h
    exact ⟨v, (mem_boxVecs c v).mpr h, rfl⟩

/-- The box addresses computed from indices alone. This is the form the kernel evaluates. -/
def boxIdx (c : Vec 4) : List Nat :=
  (List.range (c 0 + 1)).flatMap fun i => (List.range (c 1 + 1)).flatMap fun j =>
    (List.range (c 2 + 1)).flatMap fun k => (List.range (c 3 + 1)).map fun l => addrIdx c i j k l

theorem boxAddrs_eq_boxIdx (c : Vec 4) : boxAddrs c = boxIdx c := by
  simp only [boxAddrs, boxVecs, boxIdx, List.map_flatMap, List.map_map, Function.comp_def,
    addr_v4]

/-- `Σ_{e in the box} B ^ addr c e`, summed coordinate by coordinate. -/
def boxSum (β : Nat) (c : Vec 4) : Nat :=
  ((List.range (c 0 + 1)).map fun i => ((List.range (c 1 + 1)).map fun j =>
    ((List.range (c 2 + 1)).map fun k => ((List.range (c 3 + 1)).map fun l =>
      (2^β)^(addrIdx c i j k l)).sum).sum).sum).sum

theorem boxSum_eq (β : Nat) (c : Vec 4) : boxSum β c = sumPow (2^β) (boxAddrs c) := by
  simp only [boxSum, boxAddrs_eq_boxIdx, boxIdx, sumPow_flatMap, sumPow_map]

theorem sum_map_mul_left {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem sum_map_mul_right {α : Type} (l : List α) (a : Nat) (f : α → Nat) :
    (l.map fun x => f x * a).sum = (l.map f).sum * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_mul]

/-- `Σ_{t < m} b^(t*s)`. -/
def geo (b s m : Nat) : Nat := ((List.range m).map fun t => b^(t*s)).sum

/-- `boxSum` as a product of four geometric sums. The kernel evaluates this form with a
few dozen list steps instead of one step per box cell. -/
def boxSumFast (β : Nat) (c : Vec 4) : Nat :=
  geo (2^β) ((c 1 + 2) * ((c 2 + 2) * (c 3 + 2))) (c 0 + 1) *
    (geo (2^β) ((c 2 + 2) * (c 3 + 2)) (c 1 + 1) *
      (geo (2^β) (c 3 + 2) (c 2 + 1) * geo (2^β) 1 (c 3 + 1)))

theorem boxSumFast_eq (β : Nat) (c : Vec 4) : boxSumFast β c = boxSum β c := by
  have hexp : ∀ i j k l, (2^β)^(addrIdx c i j k l) =
      (2^β)^(i * ((c 1 + 2) * ((c 2 + 2) * (c 3 + 2)))) *
        ((2^β)^(j * ((c 2 + 2) * (c 3 + 2))) * ((2^β)^(k * (c 3 + 2)) * (2^β)^(l * 1))) := by
    intro i j k l
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    simp only [addrIdx, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]
    omega
  simp only [boxSum, boxSumFast, geo, hexp, sum_map_mul_left, sum_map_mul_right]

/-- Digit `B - 1` at every box address and `0` elsewhere. -/
def mask (β : Nat) (c : Vec 4) : Nat := (2^β - 1) * boxSumFast β c

theorem digit_mask {β : Nat} {c : Vec 4} (hnd : (boxAddrs c).Nodup) (p : Nat) :
    mask β c / 2^(β*p) % 2^β = (2^β - 1) * (boxAddrs c).count p := by
  have hpos : 0 < 2^β := Nat.two_pow_pos β
  rw [mask, boxSumFast_eq, boxSum_eq, ← sumPow_flatten_replicate, digit_sumPow,
    count_flatten_replicate]
  intro k
  rw [count_flatten_replicate, hnd.count]
  split <;> omega

/-! ## Packed lists of counter vectors -/

/-- A list of counter vectors, packed as one number. -/
def pack (β : Nat) (c : Vec 4) (R : List (Vec 4)) : Nat := sumPow (2^β) (R.map (addr c))

theorem pack_append (β : Nat) (c : Vec 4) (R S : List (Vec 4)) :
    pack β c (R ++ S) = pack β c R + pack β c S := by
  simp [pack, sumPow_append]

theorem pack_shift (β : Nat) (c u : Vec 4) (R : List (Vec 4)) :
    pack β c R <<< (β * addr c u) = pack β c (R.map fun v => plus v u) := by
  have h : (R.map fun v => plus v u).map (addr c) = (R.map (addr c)).map (addr c u + ·) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, addr_plus, Nat.add_comm]
  rw [Nat.shiftLeft_eq, pack, pack, h, sumPow_shift, ← pow_base, Nat.mul_comm]

theorem count_map_filter {R : List (Vec 4)} {f : Vec 4 → Nat} {q : Vec 4 → Bool} {p : Nat}
    (h : ∀ v ∈ R, f v = p → q v = true) :
    ((R.filter q).map f).count p = (R.map f).count p := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map, List.countP_map,
    List.countP_filter]
  apply List.countP_congr
  intro v hv
  simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h v hv h'⟩⟩

/-- `&&& mask` deletes exactly the vectors outside the box. -/
theorem land_mask {β : Nat} (hβ : 0 < β) {c : Vec 4} (hnd : (boxAddrs c).Nodup)
    (R : List (Vec 4)) (hR : ∀ v ∈ R, Near c v) (hlen : R.length < 2^β) :
    pack β c R &&& mask β c = pack β c (R.filter (inBox c)) := by
  have hcnt (S : List (Vec 4)) (hS : S.length < 2^β) : ∀ k, (S.map (addr c)).count k < 2^β :=
    fun k => Nat.lt_of_le_of_lt (count_le _ k) (by simpa using hS)
  apply eq_of_digits hβ
  intro p
  rw [digit_and, pack, digit_sumPow β p _ (hcnt R hlen), digit_mask hnd, pack,
    digit_sumPow β p _ (hcnt _ (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen))]
  by_cases hp : ∃ v ∈ R, addr c v = p
  · obtain ⟨v, hv, rfl⟩ := hp
    have hinj : ∀ w ∈ R, addr c w = addr c v → w = v :=
      fun w hw h => addr_inj (hR w hw) (hR v hv) h
    by_cases hb : inBox c v = true
    · rw [hnd.count]
      simp only [(addr_mem_boxAddrs (hR v hv)).mpr hb, ↓reduceIte, Nat.mul_one]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hcnt R hlen _)]
      exact (count_map_filter (fun w hw h => by rw [hinj w hw h]; exact hb)).symm
    · have hnot : addr c v ∉ boxAddrs c := fun hm => hb ((addr_mem_boxAddrs (hR v hv)).mp hm)
      rw [hnd.count]
      simp only [hnot, ↓reduceIte, Nat.mul_zero, Nat.and_zero]
      symm
      rw [List.count_eq_zero, List.mem_map]
      rintro ⟨w, hw, hwa⟩
      rw [List.mem_filter] at hw
      rw [hinj w hw.1 hwa] at hw
      exact hb hw.2
  · have h0 : (R.map (addr c)).count p = 0 := by
      rw [List.count_eq_zero, List.mem_map]
      exact fun ⟨v, hv, hva⟩ => hp ⟨v, hv, hva⟩
    rw [h0, Nat.zero_and]
    symm
    rw [List.count_eq_zero, List.mem_map]
    rintro ⟨v, hv, hva⟩
    exact hp ⟨v, (List.mem_filter.mp hv).1, hva⟩

/-! ## One column -/

/-- Bump vectors move every counter by at most one. -/
def Bump (u : Vec 4) : Prop := ∀ i, u i ≤ 1

/-- `B^addr u₁ + B^addr u₂ + B^addr u₃`. Multiplying by it shifts a packed list by the
three bump vectors at once. -/
def colMult (β : Nat) (c u₁ u₂ u₃ : Vec 4) : Nat :=
  2^(β * addr c u₁) + 2^(β * addr c u₂) + 2^(β * addr c u₃)

/-- One column with bump vectors `u₁ u₂ u₃`: shift, add, delete what left the box. A single
multiplication keeps the kernel's cache to two big numbers per column. -/
def pstep (β : Nat) (c u₁ u₂ u₃ : Vec 4) (x : Nat) : Nat :=
  (x * colMult β c u₁ u₂ u₃) &&& mask β c

/-- The same column on explicit lists. -/
def stepRoster (c u₁ u₂ u₃ : Vec 4) (R : List (Vec 4)) : List (Vec 4) :=
  ((R.map fun v => plus v u₁) ++ (R.map fun v => plus v u₂) ++
    (R.map fun v => plus v u₃)).filter (inBox c)

theorem length_stepRoster (c u₁ u₂ u₃ : Vec 4) (R : List (Vec 4)) :
    (stepRoster c u₁ u₂ u₃ R).length ≤ 3 * R.length := by
  unfold stepRoster
  have := List.length_filter_le (inBox c) ((R.map fun v => plus v u₁) ++
    (R.map fun v => plus v u₂) ++ (R.map fun v => plus v u₃))
  simp only [List.length_append, List.length_map] at this
  omega

theorem pstep_pack {β : Nat} (hβ : 0 < β) {c : Vec 4} (hnd : (boxAddrs c).Nodup)
    {u₁ u₂ u₃ : Vec 4} (h₁ : Bump u₁) (h₂ : Bump u₂) (h₃ : Bump u₃)
    (R : List (Vec 4)) (hR : ∀ v ∈ R, inBox c v = true) (hlen : 3 * R.length < 2^β) :
    pstep β c u₁ u₂ u₃ (pack β c R) = pack β c (stepRoster c u₁ u₂ u₃ R) := by
  unfold pstep stepRoster
  rw [colMult, Nat.mul_add, Nat.mul_add, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_eq, pack_shift, pack_shift, pack_shift, ← pack_append, ← pack_append]
  apply land_mask hβ hnd
  · intro v hv
    simp only [List.mem_append, List.mem_map] at hv
    rcases hv with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩ <;>
    · intro i
      have := (inBox_iff c w).mp (hR w hw) i
      have := h₁ i
      have := h₂ i
      have := h₃ i
      simp only [plus]
      omega
  · simp only [List.length_append, List.length_map]
    omega

/-! ## Whole runs -/

/-- Process the columns `ks` forward, starting from the list `R`. -/
def fwd {α : Type} (c : Vec 4) (step : α → Digit → Vec 4) :
    List α → List (Vec 4) → List (Vec 4)
  | [], R => R
  | k :: ks, R => fwd c step ks (stepRoster c (step k .a) (step k .b) (step k .c) R)

/-- The packed evaluator: one `pstep` per column. -/
def prun {α : Type} (β : Nat) (c : Vec 4) (step : α → Digit → Vec 4) : List α → Nat → Nat
  | [], x => x
  | k :: ks, x => prun β c step ks (pstep β c (step k .a) (step k .b) (step k .c) x)

theorem sum_map_filter_zero {f : Vec 4 → Nat} {q : Vec 4 → Bool} (S : List (Vec 4))
    (h : ∀ v ∈ S, q v = false → f v = 0) :
    ((S.filter q).map f).sum = (S.map f).sum := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    by_cases hq : q v = true
    · simp [hq, ih']
    · have hf := h v List.mem_cons_self (by simpa using hq)
      simp [hq, ih', hf]

theorem sum_map_add3 (R : List (Vec 4)) (f g h : Vec 4 → Nat) :
    (R.map fun v => f v + g v + h v).sum = (R.map f).sum + (R.map g).sum + (R.map h).sum := by
  induction R with
  | nil => rfl
  | cons v R ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem mass_outside {α : Type} (c : Vec 4) (step : α → Digit → Vec 4) (ks : List α)
    (v : Vec 4) (hv : inBox c v = false) : mass step (inBox c) ks v = 0 :=
  mass_zero_of_unsafe step (inBox c) (fun v => inBox c v = true) (fun _ h => h)
    (fun k d w h => by
      rw [inBox_iff] at h ⊢
      intro i
      have := h i
      simp only [plus] at this
      omega) ks v (by simp [hv])

theorem fwd_length {α : Type} (c : Vec 4) (step : α → Digit → Vec 4) (ks : List α) :
    ∀ R : List (Vec 4), (∀ v ∈ R, inBox c v = true) →
      (fwd c step ks R).length = (R.map (mass step (inBox c) ks)).sum := by
  induction ks with
  | nil =>
    intro R hR
    show R.length = (R.map fun v => bit (inBox c v)).sum
    induction R with
    | nil => rfl
    | cons v R ih =>
      rw [List.length_cons, List.map_cons, List.sum_cons, hR v List.mem_cons_self,
        ih (fun w hw => hR w (List.mem_cons_of_mem _ hw))]
      simp only [bit, ite_true]
      omega
  | cons k ks ih =>
    intro R hR
    show (fwd c step ks (stepRoster c (step k .a) (step k .b) (step k .c) R)).length = _
    have hR' : ∀ v ∈ stepRoster c (step k .a) (step k .b) (step k .c) R, inBox c v = true := by
      intro v hv
      unfold stepRoster at hv
      exact (List.mem_filter.mp hv).2
    rw [ih _ hR', stepRoster,
      sum_map_filter_zero _ (fun v _ hq => mass_outside c step ks v hq)]
    simp only [List.map_append, List.sum_append, List.map_map]
    show _ = (R.map fun v => mass step (inBox c) ks (plus v (step k .a)) +
      mass step (inBox c) ks (plus v (step k .b)) +
      mass step (inBox c) ks (plus v (step k .c))).sum
    rw [sum_map_add3]
    rfl

theorem prun_pack {α : Type} {β : Nat} (hβ : 0 < β) {c : Vec 4} (hnd : (boxAddrs c).Nodup)
    (step : α → Digit → Vec 4) (hstep : ∀ k d, Bump (step k d)) (ks : List α) :
    ∀ R : List (Vec 4), (∀ v ∈ R, inBox c v = true) → R.length * 3^ks.length < 2^β →
      prun β c step ks (pack β c R) = pack β c (fwd c step ks R) := by
  induction ks with
  | nil => intro R _ _; rfl
  | cons k ks ih =>
    intro R hR hlen
    have hp : 1 ≤ 3^ks.length := Nat.one_le_pow _ _ (by decide)
    rw [List.length_cons, Nat.pow_succ] at hlen
    have h3 : 3 * R.length < 2^β := by
      have : R.length * (1 * 3) ≤ R.length * (3^ks.length * 3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
      rw [Nat.one_mul, Nat.mul_comm] at this
      omega
    show prun β c step ks (pstep β c (step k .a) (step k .b) (step k .c) (pack β c R)) =
      pack β c (fwd c step ks (stepRoster c (step k .a) (step k .b) (step k .c) R))
    rw [pstep_pack hβ hnd (hstep k .a) (hstep k .b) (hstep k .c) R hR h3]
    apply ih
    · intro v hv
      unfold stepRoster at hv
      exact (List.mem_filter.mp hv).2
    · calc (stepRoster c (step k .a) (step k .b) (step k .c) R).length * 3^ks.length
          ≤ (3 * R.length) * 3^ks.length :=
            Nat.mul_le_mul_right _ (length_stepRoster c _ _ _ R)
        _ = R.length * (3^ks.length * 3) := by
            rw [Nat.mul_comm 3 R.length, Nat.mul_assoc, Nat.mul_comm 3]
        _ < 2^β := hlen

theorem mass_le {α : Type} (step : α → Digit → Vec 4) (accept : Vec 4 → Bool) (ks : List α) :
    ∀ v, mass step accept ks v ≤ 3^ks.length := by
  induction ks with
  | nil =>
    intro v
    show bit (accept v) ≤ 1
    cases accept v <;> decide
  | cons k ks ih =>
    intro v
    show sum3 (fun d => mass step accept ks (plus v (step k d))) ≤ 3^(ks.length+1)
    have ha := ih (plus v (step k .a))
    have hb := ih (plus v (step k .b))
    have hc := ih (plus v (step k .c))
    simp only [sum3, Nat.pow_succ]
    omega

/-- **The packed evaluator computes the box count.** -/
theorem prun_mass {α : Type} {β : Nat} (hβ : 0 < β) {c : Vec 4} (hnd : (boxAddrs c).Nodup)
    (step : α → Digit → Vec 4) (hstep : ∀ k d, Bump (step k d)) (ks : List α)
    (hks : 3^ks.length < 2^β - 1) :
    prun β c step ks 1 % (2^β - 1) = mass step (inBox c) ks (fun _ => 0) := by
  have h0 : ∀ v ∈ [(fun _ => 0 : Vec 4)], inBox c v = true := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    rw [inBox_iff]
    intro i
    exact Nat.zero_le _
  have hone : pack β c [fun _ => 0] = 1 := by simp [pack, sumPow, addr]
  have hrun := prun_pack hβ hnd step hstep ks _ h0
    (by rw [List.length_singleton, Nat.one_mul]; exact Nat.lt_of_lt_of_le hks (Nat.sub_le _ _))
  rw [hone] at hrun
  have h2 : 2 ≤ 2^β := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hβ
    simpa using this
  rw [hrun, pack, sumPow_mod_pred _ h2, List.length_map, fwd_length c step ks _ h0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (mass_le step _ ks _) hks)

/-! ## A linear-time duplicate check for the kernel -/

/-- Strictly increasing lists of naturals. -/
def increasing : List Nat → Bool
  | x :: y :: rest => decide (x < y) && increasing (y :: rest)
  | _ => true

theorem increasing_pairwise : ∀ xs : List Nat, increasing xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := increasing_pairwise (y :: rest) h.2
    refine List.Pairwise.cons ?_ ht
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ht hz)

theorem nodup_of_increasing (xs : List Nat) (h : increasing xs = true) : xs.Nodup :=
  (increasing_pairwise xs h).imp (fun h => Nat.ne_of_lt h)

end PackedBox

#print axioms PackedBox.land_mask
#print axioms PackedBox.prun_mass
