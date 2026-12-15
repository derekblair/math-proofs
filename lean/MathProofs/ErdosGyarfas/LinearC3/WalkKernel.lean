import MathProofs.ErdosGyarfas.LinearC3.Algebra

/-!
# Shared walk-unpacking and lifted-walk evaluation helpers

Common computational primitives shared by all four certificate verifiers
(`GenericKernel`, `QuadraticKernel`, `TripleKernel`, `Jordan3Kernel`):

- `walkVert bits k`: unpacks vertex `k` (3 bits) from a bit-packed walk `Nat`;
- `walkValid B walkPow walkBits`: checks `walkPow ∈ {2, 3, 4, 5}`, edge validity in
  `B.graph`, and closure of base vertices;
- `walkExp B q walkBits k`: tracks the `C₃`-exponent modulo `3` along a walk;
- `findLink links i j`: looks up a packed collision link `(i, j, childIdx)`;
- `liftedWalk`: computes the actual lifted vertices `(v_k, g_k)` in `voltageLift B.graph`
  along a checked walk, proving every step is a valid edge and relating `g_k.exp` to
  `walkExp`.
-/

namespace EGLinearC3

/-- Extract vertex `k` (3-bit field) from a bit-packed walk `Nat`. -/
def walkVert (bits k : ℕ) : ℕ :=
  (bits >>> (3 * k)) % 8

/-- Length `2 ^ walkPow` via bit shift. -/
def walkLen (walkPow : ℕ) : ℕ :=
  1 <<< walkPow

/-- Check that `f k = true` for all `k < n`. -/
def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

theorem allLt_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    allLt n f = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ k hk
      by_cases hkn : k = n
      · exact hkn ▸ hn
      · exact hlt k (by omega)
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

/-- Check that a bit-packed walk has valid dyadic length `4, 8, 16, 32`, closes at its
starting base vertex, and uses only edges of `B.graph`. -/
def walkValid (B : BaseKind) (walkPow walkBits : ℕ) : Bool :=
  Nat.ble 2 walkPow && Nat.ble walkPow 5 &&
  Nat.beq (walkVert walkBits 0) (walkVert walkBits (walkLen walkPow)) &&
  allLt (walkLen walkPow) (fun k => B.adjBool (walkVert walkBits k) (walkVert walkBits (k + 1)))

theorem walkLen_eq_pow (walkPow : ℕ) : walkLen walkPow = 2 ^ walkPow := by
  simp [walkLen, Nat.shiftLeft_eq]

theorem walkValid_bounds {B : BaseKind} {walkPow walkBits : ℕ}
    (h : walkValid B walkPow walkBits = true) :
    2 ≤ walkPow ∧ walkPow ≤ 5 ∧
    walkVert walkBits 0 = walkVert walkBits (2 ^ walkPow) ∧
    ∀ k < 2 ^ walkPow, B.adjBool (walkVert walkBits k) (walkVert walkBits (k + 1)) = true := by
  unfold walkValid at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, walkLen_eq_pow, allLt_eq_true_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- One step of the `C₃` exponent tracker along edge `(u, v)`. -/
def stepExp (B : BaseKind) (q u v e : ℕ) : ℕ :=
  if u < v then
    match B.chordIdxOrdered u v with
    | some idx => (e + BaseKind.qDigit q idx) % 3
    | none => e
  else
    match B.chordIdxOrdered v u with
    | some idx => (e + 3 - BaseKind.qDigit q idx) % 3
    | none => e

/-- Exponent modulo `3` after `k` steps of `walkBits`. -/
def walkExp (B : BaseKind) (q walkBits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stepExp B q (walkVert walkBits k) (walkVert walkBits (k + 1))
      (walkExp B q walkBits k)

/-- Look up the child node index for collision pair `(i, j)` in a packed link list,
where each entry is `i + 32 * (j + 32 * childIdx)`. -/
def findLink : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | entry :: rest, i, j =>
      if entry % 32 == i && (entry / 32) % 32 == j then some (entry / 1024)
      else findLink rest i j

/-- Compute the lifted group element along the first `k` steps of a valid walk
starting from the identity sheet `1` in `voltageLift B.graph (gaugedVoltage B c)`. -/
def liftedGroup (B : BaseKind) {H : Type*} [Group H] (c : Fin B.numChords → H)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    (k : ℕ) → k ≤ 2 ^ walkPow → H
  | 0, _ => 1
  | k + 1, hk =>
      let hbd := walkValid_bounds hvalid
      let hadj := hbd.2.2.2 k (by omega)
      let u : Fin B.numVerts := ⟨walkVert walkBits k, BaseKind.adjBool_lt_left hadj⟩
      let v : Fin B.numVerts := ⟨walkVert walkBits (k + 1), BaseKind.adjBool_lt_right hadj⟩
      liftedGroup B c hvalid k (by omega) * gaugedVoltage B c u v

/-- The lifted vertex at step `k : Fin (2 ^ walkPow)` along a valid walk. -/
def liftedVert (B : BaseKind) {H : Type*} [Group H] (c : Fin B.numChords → H)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true)
    (k : Fin (2 ^ walkPow)) : Fin B.numVerts × H :=
  let hbd := walkValid_bounds hvalid
  let hadj := hbd.2.2.2 k.val k.isLt
  (⟨walkVert walkBits k.val, BaseKind.adjBool_lt_left hadj⟩,
   liftedGroup B c hvalid k.val (Nat.le_of_lt k.isLt))

/-- If the final lifted group element at step `2 ^ walkPow` equals `1`, then `liftedVert`
forms a closed walk in `voltageLift B.graph (gaugedVoltage B c)`. -/
theorem liftedVert_closes (B : BaseKind) {H : Type*} [Group H] (c : Fin B.numChords → H)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true)
    (hclose : liftedGroup B c hvalid (2 ^ walkPow) (le_refl _) = 1) :
    ∀ k : Fin (2 ^ walkPow),
      (voltageLift B.graph (gaugedVoltage B c) (gaugedVoltage_symm B c)).Adj
        (liftedVert B c hvalid k) (liftedVert B c hvalid (next k)) := by
  intro k
  have hbd := walkValid_bounds hvalid
  have hadj_k : B.adjBool (walkVert walkBits k.val) (walkVert walkBits (k.val + 1)) = true :=
    hbd.2.2.2 k.val k.isLt
  have hstep_adj : B.graph.Adj
      ⟨walkVert walkBits k.val, BaseKind.adjBool_lt_left hadj_k⟩
      ⟨walkVert walkBits (k.val + 1), BaseKind.adjBool_lt_right hadj_k⟩ :=
    (BaseKind.adjBool_eq_true_iff B _ _).1 hadj_k
  by_cases hlast : k.val + 1 = 2 ^ walkPow
  · have hpos : 0 < 2 ^ walkPow := Nat.pow_pos (by omega)
    have hnext : next k = ⟨0, hpos⟩ := Fin.ext (by simp [next, hlast])
    rw [hnext]
    have hv0 : (liftedVert B c hvalid ⟨0, hpos⟩).1 =
        ⟨walkVert walkBits (k.val + 1), BaseKind.adjBool_lt_right hadj_k⟩ := by
      ext
      dsimp only [liftedVert]
      rw [hlast]
      exact hbd.2.2.1
    refine ⟨?_, ?_⟩
    · rw [hv0]; exact hstep_adj
    · change (1 : H) = liftedGroup B c hvalid k.val (Nat.le_of_lt k.isLt) *
        gaugedVoltage B c (liftedVert B c hvalid k).1 (liftedVert B c hvalid ⟨0, hpos⟩).1
      rw [hv0]
      have hrec : liftedGroup B c hvalid (k.val + 1) (by omega) =
          liftedGroup B c hvalid k.val (Nat.le_of_lt k.isLt) *
            gaugedVoltage B c ⟨walkVert walkBits k.val, BaseKind.adjBool_lt_left hadj_k⟩
              ⟨walkVert walkBits (k.val + 1), BaseKind.adjBool_lt_right hadj_k⟩ := rfl
      have hclose' : liftedGroup B c hvalid (k.val + 1) (by omega) = 1 := by
        simpa only [hlast] using hclose
      rw [← hclose']
      exact hrec
  · have hlt : k.val + 1 < 2 ^ walkPow := by omega
    have hnext : next k = ⟨k.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [hnext]
    refine ⟨?_, ?_⟩
    · exact hstep_adj
    · rfl

theorem chordIdxFin_eq_none {B : BaseKind} {u v : ℕ}
    (h : B.chordIdxOrdered u v = none) : B.chordIdxFin u v = none := by
  unfold BaseKind.chordIdxFin
  split
  · rename_i i hi; rw [h] at hi; cases hi
  · rfl

theorem chordIdxFin_eq_some {B : BaseKind} {u v idx : ℕ}
    (h : B.chordIdxOrdered u v = some idx) :
    B.chordIdxFin u v = some ⟨idx, BaseKind.chordIdxOrdered_lt h⟩ := by
  unfold BaseKind.chordIdxFin
  split
  · rename_i i hi
    rw [h] at hi
    cases hi
    rfl
  · rename_i hi; rw [h] at hi; cases hi

/-- The `C₃`-exponent of `liftedGroup` equals `(walkExp B q walkBits k : ZMod 3)`. -/
theorem liftedGroup_exp (B : BaseKind) {A : Type*} [AddCommGroup A] (act : C3Action A)
    (q : ℕ) (a : Fin B.numChords → A)
    {walkPow walkBits : ℕ} (hvalid : walkValid B walkPow walkBits = true) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ walkPow),
      (liftedGroup B (fun i => (⟨a i, decodeQ B.numChords q i⟩ : SemidirectC3 act)) hvalid k hk).exp =
        (walkExp B q walkBits k : ZMod 3) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [liftedGroup, walkExp]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    dsimp only [liftedGroup, walkExp, stepExp, gaugedVoltage]
    rw [SemidirectC3.mul_exp, ih']
    split_ifs with hlt
    · cases h : B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none =>
        rw [chordIdxFin_eq_none h]; simp
      | some idx =>
        rw [chordIdxFin_eq_some h]
        simp only [decodeQ]
        rw [ZMod.natCast_mod, Nat.cast_add]
    · cases h : B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none =>
        rw [chordIdxFin_eq_none h]; simp
      | some idx =>
        rw [chordIdxFin_eq_some h]
        simp only [SemidirectC3.inv_exp, decodeQ]
        have hdig_lt : BaseKind.qDigit q idx < 3 := Nat.mod_lt _ (by omega)
        have hcast : ((walkExp B q walkBits k + 3 - BaseKind.qDigit q idx) % 3 : ℕ) =
            ((walkExp B q walkBits k + (3 - BaseKind.qDigit q idx)) % 3 : ℕ) := by
          congr 1; omega
        rw [hcast]
        have hz : (((walkExp B q walkBits k + (3 - BaseKind.qDigit q idx)) % 3 : ℕ) : ZMod 3) =
            (walkExp B q walkBits k : ZMod 3) + -(BaseKind.qDigit q idx : ZMod 3) := by
          have h3 : (3 : ZMod 3) = 0 := rfl
          have hsub : ((3 - BaseKind.qDigit q idx : ℕ) : ZMod 3) =
              (3 : ZMod 3) - (BaseKind.qDigit q idx : ZMod 3) :=
            Nat.cast_sub (by omega)
          rw [ZMod.natCast_mod, Nat.cast_add, hsub, h3, zero_sub]
        exact hz.symm

/-- `walkExp` is always `< 3`. -/
theorem walkExp_lt (B : BaseKind) (q walkBits : ℕ) : ∀ k, walkExp B q walkBits k < 3
  | 0 => by simp [walkExp]
  | k + 1 => by
    unfold walkExp stepExp
    split_ifs
    · cases B.chordIdxOrdered (walkVert walkBits k) (walkVert walkBits (k + 1)) with
      | none => exact walkExp_lt B q walkBits k
      | some _ => exact Nat.mod_lt _ (by omega)
    · cases B.chordIdxOrdered (walkVert walkBits (k + 1)) (walkVert walkBits k) with
      | none => exact walkExp_lt B q walkBits k
      | some _ => exact Nat.mod_lt _ (by omega)

/-- Equal exponents in `ZMod 3` imply equal `walkExp` naturals. -/
theorem walkExp_eq_of_zmod_eq (B : BaseKind) (q walkBits i j : ℕ)
    (h : (walkExp B q walkBits i : ZMod 3) = (walkExp B q walkBits j : ZMod 3)) :
    walkExp B q walkBits i = walkExp B q walkBits j := by
  have hi := walkExp_lt B q walkBits i
  have hj := walkExp_lt B q walkBits j
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
  exact hv

end EGLinearC3
