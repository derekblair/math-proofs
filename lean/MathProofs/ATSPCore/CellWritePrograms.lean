import MathProofs.ATSPCore.CellWrite
import MathProofs.ATSPCore.CellEmitPrograms

/-! Producing a program on cells. Three stages write the dense code of a
program with at most `k` instructions from its description. The first writes
the numbers of the inputs under an order, one constant gate per number cell.
The second writes the blueprint, one gate per bit, from the tags, tables and
register offsets of the program and the number cells (`writeNet`). The third
is the emitter, one block per bit of the image. The assembler is fixed by the
program, the instruction bound, the two widths and the input order; from every
store it writes the image within `buildTime` and touches no other cell. By
`image_unique` the written cells determine the program. The time is at most
the sixth power of the largest dimension plus two. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Meter
open ATSPCore.Cells

section Numbers
variable {C : Type} {I O : Type} [DecidableEq I] {k q w : ℕ}

/-- The numbers of the inputs under the order `enc`: one cell per input and
bit of its number. -/
def numbersCmd [Fintype I] [Emit.Enum I] (enc : I → ℕ) (nc : I × Fin q → C) : Cmd C :=
  writeFrom (Emit.Enum.items (I × Fin q)) nc (fun p => .inl (bit p.2.val (enc p.1)))

omit [DecidableEq I] in
/-- The number cells: one per input and bit. -/
lemma count_numbers [Fintype I] [Emit.Enum I] :
    (Emit.Enum.items (I × Fin q)).length = Fintype.card I * q := by
  rw [Emit.Enum.count]
  simp

/-- The numbers are written in one gate per number cell, touching no other
cell. -/
theorem numbersCmd_run [DecidableEq C] [Fintype I] [Emit.Enum I] (enc : I → ℕ) (nc : I × Fin q → C)
    (inj : ∀ x y, nc x = nc y → x = y) (s : Store C) :
    ∃ s' t, Runs (numbersCmd enc nc) s s' t ∧ t ≤ Fintype.card I * q ∧
      (∀ i b, s' (nc (i, b)) = bit b.val (enc i)) ∧
      ∀ z, (∀ x, nc x ≠ z) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    writeFrom_run (Emit.Enum.items (I × Fin q)) nc (fun p => .inl (bit p.2.val (enc p.1)))
      (Emit.Enum.nodup) inj (fun x _ d hd y _ => nomatch hd) 1 (fun x _ => le_rfl) s
  refine ⟨s', t, run, ht.trans ?_, fun i b => (val (i, b) (Emit.Enum.full _)).trans rfl,
    fun z hz => keep z fun x _ => hz x⟩
  rw [count_numbers]
  omega

end Numbers

section Assemble
variable {C : Type} {I O : Type} [DecidableEq I] {k q w : ℕ}

/-- The assembler on given cells: the numbers of the inputs, then the
blueprint, then the image. -/
def assembleCmd [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (enc : I → ℕ) (c : Net I O)
    (k q w : ℕ) (nc : I × Fin q → C) (bpc : Bp O k q w → C) (clc : Code I O k → C) : Cmd C :=
  .seq (numbersCmd enc nc)
    (.seq (writeNet c k q w (fun i b => nc (i, b)) bpc) (emitCmd q w bpc clc enc))

omit [DecidableEq I] in
/-- The time of the assembly: one gate per number cell and per bit of the
blueprint, and one block per bit of the image. -/
def buildTime (i o k q w : ℕ) : ℕ :=
  i * q + (k * (9 + 2 * q + 2 * w) + o * (2 + q + w)) + netSize i o k * max (w + 3) (q + 2)

/-- From any store, the assembler writes the numbers of the inputs, then the
blueprint of the program, then its image, within `buildTime`, and changes no
other cell. -/
theorem assembleCmd_run [DecidableEq C] [Fintype I] [Emit.Enum I] [DecidableEq O] [Fintype O]
    [Emit.Enum O]
    (c : Net I O) (k q w : ℕ) (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q)
    (hinj : Function.Injective enc) (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w)
    (nc : I × Fin q → C) (bpc : Bp O k q w → C) (clc : Code I O k → C)
    (hnc : ∀ x y, nc x = nc y → x = y) (hbpc : ∀ x y, bpc x = bpc y → x = y)
    (hclc : ∀ x y, clc x = clc y → x = y) (nb : ∀ p x, nc p ≠ bpc x)
    (nl : ∀ p y, nc p ≠ clc y) (bl : ∀ x y, bpc x ≠ clc y) (s : Store C) :
    ∃ s' t, Runs (assembleCmd enc c k q w nc bpc clc) s s' t ∧
      t ≤ buildTime (Fintype.card I) (Fintype.card O) k q w ∧
      (∀ i b, s' (nc (i, b)) = bit b.val (enc i)) ∧
      (∀ x, s' (bpc x) = blueprint enc c k q w x) ∧
      (∀ y, s' (clc y) = image k c y) ∧
      ∀ z, (∀ p, z ≠ nc p) → (∀ x, z ≠ bpc x) → (∀ y, z ≠ clc y) → s' z = s z := by
  obtain ⟨s₁, t₁, r₁, ht₁, v₁, k₁⟩ := numbersCmd_run enc nc hnc s
  obtain ⟨s₂, t₂, r₂, ht₂, v₂, k₂⟩ :=
    writeNet_run c k q w enc (fun i b => nc (i, b)) bpc hbpc (fun i b x => nb (i, b) x) s₁ v₁
  obtain ⟨s₃, t₃, r₃, ht₃, v₃, k₃⟩ :=
    emitCmd_run c k q w enc henc hinj hk hw bpc clc hclc bl s₂ v₂
  rw [atom_count] at ht₃
  refine ⟨s₃, t₁ + (t₂ + t₃), r₁.seq (r₂.seq r₃), ?_, fun i b => ?_, fun x => ?_, v₃,
    fun z h1 h2 h3 => ?_⟩
  · unfold buildTime
    omega
  · rw [k₃ _ (fun y => nl (i, b) y), k₂ _ fun x h => nb (i, b) x h.symm]
    exact v₁ i b
  · rw [k₃ _ (fun y => bl x y)]
    exact v₂ x
  · rw [k₃ z h3, k₂ z fun x h => h2 x h.symm, k₁ z fun p h => h1 p h.symm]

/-- The cells of the assembler on its own: the numbers of the inputs, the
blueprint and the code. -/
abbrev AsmRoom (I O : Type) (k q w : ℕ) := (I × Fin q) ⊕ Bp O k q w ⊕ Code I O k

/-- The equality decision of the cells of the assembler, named once. -/
instance [DecidableEq O] (k q w : ℕ) : DecidableEq (AsmRoom I O k q w) := by
  infer_instance

/-- The assembler on its own cells. -/
def assembler [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O] (enc : I → ℕ) (c : Net I O)
    (k q w : ℕ) : Cmd (AsmRoom I O k q w) :=
  .seq (numbersCmd enc (fun p => Sum.inl p))
    (.seq (writeNet c k q w (fun i b => Sum.inl (i, b)) (fun x => Sum.inr (Sum.inl x)))
      (emitCmd q w (fun x => Sum.inr (Sum.inl x)) (fun y => Sum.inr (Sum.inr y)) enc))

/-- From any store, the assembler writes the numbers of the inputs, the
blueprint of the program and its image within `buildTime`, and changes no
other cell. -/
theorem cell_assemble [Fintype I] [Emit.Enum I] [DecidableEq O] [Fintype O] [Emit.Enum O]
    (c : Net I O) (k q w : ℕ)
    (enc : I → ℕ) (henc : ∀ i, enc i < 2 ^ q) (hinj : Function.Injective enc)
    (hk : c.ops.length ≤ k) (hw : k ≤ 2 ^ w) (s : Store (AsmRoom I O k q w)) :
    ∃ s' t, Runs (assembler enc c k q w) s s' t ∧
      t ≤ buildTime (Fintype.card I) (Fintype.card O) k q w ∧
      (∀ i b, s' (Sum.inl (i, b)) = bit b.val (enc i)) ∧
      (∀ x, s' (Sum.inr (Sum.inl x)) = blueprint enc c k q w x) ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ p, z ≠ Sum.inl p) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z :=
  assembleCmd_run (C := AsmRoom I O k q w) c k q w enc henc hinj hk hw
    (fun p => Sum.inl p) (fun x => Sum.inr (Sum.inl x)) (fun y => Sum.inr (Sum.inr y))
    (fun _ _ h => Sum.inl.inj h)
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    (fun _ _ h => Sum.inl_ne_inr h) (fun _ _ h => Sum.inl_ne_inr h)
    (fun _ _ h => Sum.inl_ne_inr (Sum.inr.inj h)) s

/-- The assembler mentions only the number, blueprint and code cells. -/
lemma assembler_cells [Fintype I] [DecidableEq O] [Fintype O] [Emit.Enum I] [Emit.Enum O] (enc : I → ℕ)
    (c : Net I O)
    (k q w : ℕ) {Q : AsmRoom I O k q w → Prop}
    (hn : ∀ p : I × Fin q, Q (Sum.inl p))
    (hb : ∀ x : Bp O k q w, Q (Sum.inr (Sum.inl x)))
    (hc : ∀ y : Code I O k, Q (Sum.inr (Sum.inr y))) (z : AsmRoom I O k q w)
    (hz : z ∈ (assembler enc c k q w).cells) : Q z := by
  have h1 : (numbersCmd enc (fun p => Sum.inl (p : I × Fin q))).Uses Q :=
    writeFrom_uses _ _ _ (fun x _ => hn x) fun x _ d hd => nomatch hd
  have h2 : (writeNet c k q w (fun i b => Sum.inl (i, b))
      (fun x => Sum.inr (Sum.inl x))).Uses Q :=
    writeNet_uses c k q w _ _ hb fun i b => hn (i, b)
  have h3 : (emitCmd q w (fun x => Sum.inr (Sum.inl x))
      (fun y : Code I O k => Sum.inr (Sum.inr y)) enc).Uses Q :=
    uses_each.mpr fun a _ => uses_atomCmd q w _ _ enc hb hc a
  have h : (assembler enc c k q w).Uses Q := ⟨h1, h2, h3⟩
  exact ((uses_cells (assembler enc c k q w)).mono (fun z hz => h.cells z hz)).cells z hz

omit [DecidableEq I] in
/-- The code of the assembler: four gates per number cell and per bit of the
blueprint, one block of at most `2w + 7` or `2q + 5` gates per bit of the
image, and the sequencing. -/
lemma assembler_size [Fintype I] [DecidableEq O] [Fintype O] [Emit.Enum I] [Emit.Enum O] (enc : I → ℕ)
    (c : Net I O)
    (k q w : ℕ) : (assembler enc c k q w).size ≤
      (Fintype.card I * q + (k * (9 + 2 * q + 2 * w) + Fintype.card O * (2 + q + w))) * 4 +
        (netSize (Fintype.card I) (Fintype.card O) k * (max (2 * w + 7) (2 * q + 5) + 1) + 1) + 4 := by
  unfold assembler numbersCmd
  have h1 := writeFrom_size (C := AsmRoom I O k q w) (Emit.Enum.items (I × Fin q))
    (fun p => Sum.inl (p : I × Fin q)) (fun p => .inl (bit p.2.val (enc p.1))) 1 (fun x _ => le_rfl)
  rw [count_numbers] at h1
  have h2 := writeNet_size (C := AsmRoom I O k q w) c k q w (fun i b => Sum.inl (i, b))
    (fun x => Sum.inr (Sum.inl x))
  have h3 := emitCmd_size (C := AsmRoom I O k q w) q (fun x => Sum.inr (Sum.inl x))
    (fun y => Sum.inr (Sum.inr y)) enc
  simp only [Cmd.size]
  omega

end Assemble

section Bound

/-- A linear term with a small slope and a small constant is below the fifth
power of its variable plus two. -/
lemma linear_le_pow5 (c d M : ℕ) (hc : c ≤ 16) (hd : d ≤ 32) : c * M + d ≤ (M + 2) ^ 5 := by
  rcases Nat.lt_or_ge M 2 with h | h
  · have e : M = 0 ∨ M = 1 := by omega
    rcases e with e | e
    · subst e
      simpa using hd
    · subst e
      have h4 : (1 : ℕ) + 2 = 3 := rfl
      rw [h4]
      norm_num
      omega
  · have h4 : 16 ≤ M ^ 4 := by
      have := Nat.pow_le_pow_left h 4
      simpa using this
    have hp : M ^ 4 * (M + 2) ≤ (M + 2) ^ 5 := by
      rw [show (M + 2) ^ 5 = (M + 2) ^ 4 * (M + 2) from Nat.pow_succ (M + 2) 4]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right M 2) 4)
    have hm : 16 * M ≤ M ^ 4 * M := Nat.mul_le_mul_right M h4
    have h2 : 32 ≤ 2 * M ^ 4 := by
      have := Nat.mul_le_mul_left 2 h4
      omega
    have hcm : c * M ≤ 16 * M := Nat.mul_le_mul_right M hc
    nlinarith

/-- The assembly time in closed form: the sixth power of the largest of the
two dimensions and the instruction bound, plus two. -/
lemma buildTime_le (i o k : ℕ) :
    buildTime i o k (Nat.clog 2 i) (Nat.clog 2 k) ≤ (max i (max o k) + 2) ^ 6 := by
  have hq : Nat.clog 2 i ≤ i := clog_le i
  have hw : Nat.clog 2 k ≤ k := clog_le k
  have hemit := emitTime_le i o k
  have hlin : 7 * max i (max o k) + 11 ≤ (max i (max o k) + 2) ^ 5 :=
    linear_le_pow5 7 11 _ (by omega) (by omega)
  have hmul : max i (max o k) * (7 * max i (max o k) + 11) ≤
      max i (max o k) * (max i (max o k) + 2) ^ 5 :=
    Nat.mul_le_mul_left _ hlin
  have hi : i ≤ max i (max o k) := by omega
  have ho : o ≤ max i (max o k) := by omega
  have hk : k ≤ max i (max o k) := by omega
  have a1 : i * Nat.clog 2 i ≤ max i (max o k) * max i (max o k) :=
    Nat.mul_le_mul hi (hq.trans hi)
  have a2 : k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) ≤
      max i (max o k) * (9 + 4 * max i (max o k)) :=
    Nat.mul_le_mul hk (by omega)
  have a3 : o * (2 + Nat.clog 2 i + Nat.clog 2 k) ≤ max i (max o k) * (2 + 2 * max i (max o k)) :=
    Nat.mul_le_mul ho (by omega)
  have hpow : (max i (max o k) + 2) ^ 6 = (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := by
    exact Nat.pow_succ _ _
  have hlast : max i (max o k) * (max i (max o k) + 2) ^ 5 + (max i (max o k) + 2) ^ 5 ≤
      (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := by
    have := Nat.mul_le_mul_right ((max i (max o k) + 2) ^ 5)
      (show max i (max o k) + 1 ≤ max i (max o k) + 2 by omega)
    nlinarith
  have w1 : i * Nat.clog 2 i + (k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) +
      o * (2 + Nat.clog 2 i + Nat.clog 2 k)) ≤
      max i (max o k) * (7 * max i (max o k) + 11) := by
    nlinarith [a1, a2, a3]
  unfold buildTime
  calc i * Nat.clog 2 i + (k * (9 + 2 * Nat.clog 2 i + 2 * Nat.clog 2 k) +
        o * (2 + Nat.clog 2 i + Nat.clog 2 k)) + netSize i o k * max (Nat.clog 2 k + 3) (Nat.clog 2 i + 2)
      ≤ max i (max o k) * (7 * max i (max o k) + 11) + emitTime i o k :=
        Nat.add_le_add_right w1 _
    _ ≤ max i (max o k) * (max i (max o k) + 2) ^ 5 + (max i (max o k) + 2) ^ 5 :=
        Nat.add_le_add hmul hemit
    _ ≤ (max i (max o k) + 2) ^ 5 * (max i (max o k) + 2) := hlast
    _ = (max i (max o k) + 2) ^ 6 := hpow.symm

end Bound

section Assembled
variable [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

/-- A program with at most `k` instructions is assembled when, from every
store, the assembler writes the numbers of the inputs under `index`, then its
blueprint and then its image within `buildTime` and touches no other cell. -/
def Assembled (c : Net I O) (k : ℕ) : Prop :=
  ∀ s : Store (AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
    ∃ s' t, Runs (assembler index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ buildTime (Fintype.card I) (Fintype.card O) k (Nat.clog 2 (Fintype.card I))
        (Nat.clog 2 k) ∧
      (∀ i b, s' (Sum.inl (i, b)) = bit b.val (index i)) ∧
      (∀ x, s' (Sum.inr (Sum.inl x)) =
        blueprint index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ p, z ≠ Sum.inl p) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z

/-- Every program of at most `k` instructions is assembled within the time
of the two dimensions and `k`. -/
theorem assembled_of_size (c : Net I O) (k : ℕ) (hk : c.ops.length ≤ k) : Assembled c k :=
  fun s => cell_assemble c k _ _ index (fun i => index_lt i) index_injective hk
    (Nat.le_pow_clog (by omega) k) s

/-- The assembly time in closed form: the sixth power of the largest of the
two dimensions and the instruction bound, plus two. -/
theorem Assembled.sixth {c : Net I O} {k : ℕ} (h : Assembled c k)
    (s : Store (AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))) :
    ∃ s' t, Runs (assembler index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 6 ∧
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ z, (∀ p, z ≠ Sum.inl p) → (∀ x, z ≠ Sum.inr (Sum.inl x)) →
        (∀ y, z ≠ Sum.inr (Sum.inr y)) → s' z = s z := by
  obtain ⟨s', t, run, ht, num, bp, img, keep⟩ := h s
  exact ⟨s', t, run, ht.trans (buildTime_le _ _ _), img, keep⟩

/-- An assembled program is determined by the cells the assembler writes: no
other program of at most `k` instructions has that image. -/
theorem Assembled.unique {c : Net I O} {k : ℕ} (hk : c.ops.length ≤ k)
    (s : Store (AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))) :
    ∃ s' : Store (AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
      (∀ y, s' (Sum.inr (Sum.inr y)) = image k c y) ∧
      ∀ d : Net I O, d.ops.length ≤ k → image k d = (fun y => s' (Sum.inr (Sum.inr y))) → d = c := by
  obtain ⟨s', t, run, ht, num, bp, img, keep⟩ := assembled_of_size c k hk s
  refine ⟨s', img, fun d hd hval => ?_⟩
  refine image_unique hd hk (funext fun y => ?_)
  rw [show image k d y = s' (Sum.inr (Sum.inr y)) from congrFun hval y]
  exact img y

/-- The assembler mentions only its own cells. -/
theorem Assembled.cells (c : Net I O) (k : ℕ) {Q : AsmRoom I O k (Nat.clog 2 (Fintype.card I))
    (Nat.clog 2 k) → Prop}
    (hn : ∀ p : I × Fin (Nat.clog 2 (Fintype.card I)), Q (Sum.inl p))
    (hb : ∀ x : Bp O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k), Q (Sum.inr (Sum.inl x)))
    (hc : ∀ y : Code I O k, Q (Sum.inr (Sum.inr y)))
    (z : AsmRoom I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k))
    (hz : z ∈ (assembler index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)).cells) : Q z :=
  assembler_cells index c k _ _ hn hb hc z hz

end Assembled

section Engines
variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- Each generated program is assembled within the time of its gate bound. -/
theorem assembled_cand (b k a : ℕ) : Assembled (candNet V I b k a) (candCost (Fintype.card V) k a b) :=
  assembled_of_size _ _ (cand_size V I b k a)

/-- The fixed-map engine is assembled within the time of its gate bound. -/
theorem assembled_typed {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
    Assembled (typedNet V I r b) (gOracleCost (Fintype.card V) (typedCost (Fintype.card V) b)) :=
  assembled_of_size _ _ (typed_size V I r b)

/-- The walk oracle is assembled within the time of its gate bound. -/
theorem assembled_oracle (b L : ℕ) :
    Assembled (oracleNet V I b L) (obstructionGates (Fintype.card V) (Fintype.card I) b L) :=
  assembled_of_size _ _ (oracle_size b L)

/-- The detector is assembled within the time of its gate bound. -/
theorem assembled_detect (b : ℕ) :
    Assembled (detectNet V I b) (Fintype.card (V × V) * testCost (Fintype.card I) b) :=
  assembled_of_size _ _ (detectProgram V I b).size

/-- The interface circuit is assembled within the time of its gate bound. -/
theorem assembled_wiring (b : ℕ) :
    Assembled (Emit.wiring V I b) (Fintype.card (Emit.Outlet V I b) * 6) :=
  assembled_of_size _ _ (Emit.wiringProgram V I b).size

/-- The matcher is assembled within the time of its gate bound. -/
theorem assembled_match (b : ℕ) :
    Assembled (Chip.matchNet V I b) (Chip.matchGates (Fintype.card V) (Fintype.card I) b) :=
  assembled_of_size _ _ (Chip.match_size (b := b))

/-- The guard is assembled within the time of its instruction count. -/
theorem assembled_guard (L : ℕ) :
    Assembled (Guard.guardNet V I L) ((Guard.guardProgram V I L).net.ops.length) :=
  assembled_of_size _ _ le_rfl

end Engines

section Programs
variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

section Units
set_option synthInstance.maxSize 4096

/-- The sum program is assembled within the time of its instruction bound. -/
theorem assembled_plus (b : ℕ) : Assembled (plusNet b) (sumSize b) :=
  assembled_of_size _ _ (plus_size b)

/-- The minimum program is assembled within the time of its instruction bound. -/
theorem assembled_least (b : ℕ) : Assembled (leastNet b) (minSize b) :=
  assembled_of_size _ _ (least_size b)

/-- Both arithmetic programs of any arithmetic pair at width `b`, the three
pairs of a kit included, are assembled within the time of their common bound
`scalarGates b`. -/
theorem assembled_arithmetic (b : ℕ) (c : Arithmetic b) :
    Assembled c.plus (scalarGates b) ∧ Assembled c.least (scalarGates b) :=
  ⟨assembled_of_size _ _ c.addSize, assembled_of_size _ _ c.minSize⟩

/-- The selection step is assembled within the time of its instruction bound. -/
theorem assembled_step : Assembled (Pick.stepProgram V).net (stepSize (Fintype.card V)) :=
  assembled_of_size _ _ (Pick.stepProgram V).size

end Units

section Guess

-- The guess cells are a finite indexed type for the construction model.
open scoped Circuit.GuessSlot

/-- The guess engine is assembled within the time of its gate bound. -/
theorem assembled_guess (b a : ℕ) :
    Assembled (guessNet V I b a) (gOracleCost (Fintype.card V) (guessCost (Fintype.card V) a b)) :=
  assembled_of_size _ _ (guess_size V I b a)

end Guess

end Programs

end ATSPCore.Build
