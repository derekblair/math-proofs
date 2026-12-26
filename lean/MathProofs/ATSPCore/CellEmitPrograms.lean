import MathProofs.ATSPCore.CellEmit
import MathProofs.ATSPCore.SelectBits
import MathProofs.ATSPCore.TypedGuessGates
import MathProofs.ATSPCore.TypedSmallSearch
import MathProofs.ATSPCore.OverlayBits
import MathProofs.ATSPCore.Rewire

/-! Construction bounds for the generated programs. The index of an input is
its number in the enumeration of its type, so the widths of the blueprint are
the two binary logarithms. A program with at most `k` instructions is
constructed within `emitTime`: one block per bit of its image, each within
the wider of the two block bounds. That time is at most the fifth power of
the largest dimension plus two. Each generated program whose instruction
bound is proved is constructed within the time of that bound. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Meter
open ATSPCore.Cells

/-- The index of an input: its number in the enumeration of its type. -/
noncomputable def index [Fintype I] (i : I) : ℕ := (Fintype.equivFin I i).val

lemma index_lt [Fintype I] (i : I) : index (I := I) i < 2 ^ Nat.clog 2 (Fintype.card I) := by
  exact lt_of_lt_of_le (Fintype.equivFin I i).isLt (Nat.le_pow_clog (by omega) _)

lemma index_injective [Fintype I] : Function.Injective (index : I → ℕ) := fun _ _ h =>
  (Fintype.equivFin I).injective (Fin.val_injective h)

lemma clog_le (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact Nat.lt_two_pow_self.le

/-- The construction time of a program with at most `k` instructions over `i`
inputs and `o` outputs. -/
def emitTime (i o k : ℕ) : ℕ := netSize i o k * max (Nat.clog 2 k + 3) (Nat.clog 2 i + 2)

lemma pow5_bound {M : ℕ} (hM : 2 ≤ M) : 11 * M * M * (M + 3) ≤ (M + 2) ^ 5 := by
  have h3 : M * M * (M + 3) ≤ (M + 2) ^ 3 := by
    simp only [Nat.pow_succ]
    nlinarith
  have h2 : 11 ≤ (M + 2) ^ 2 := by
    simp only [Nat.pow_two]
    nlinarith
  have h := Nat.mul_le_mul h2 (le_refl ((M + 2) ^ 3))
  rw [← Nat.pow_add] at h
  simpa [mul_assoc] using (Nat.mul_le_mul (le_refl 11) h3).trans h

/-- The construction time is at most the fifth power of the largest dimension
plus two. -/
lemma emitTime_le (i o k : ℕ) : emitTime i o k ≤ (max i (max o k) + 2) ^ 5 := by
  unfold emitTime netSize
  have hc1 := clog_le k
  have hc2 := clog_le i
  have hmax : max (Nat.clog 2 k + 3) (Nat.clog 2 i + 2) ≤ max i (max o k) + 3 := max_le (by omega) (by omega)
  have hk : k ≤ max i (max o k) := by omega
  have ho : o ≤ max i (max o k) := by omega
  have h1 : k * (2 * 2 + 2 * (i + k) + 1) + o * (i + k) ≤ 11 * (max i (max o k)) * (max i (max o k)) := by
    rcases Nat.eq_zero_or_pos (max i (max o k)) with h | h
    · have e1 : i = 0 := by omega
      have e2 : k = 0 := by omega
      have e3 : o = 0 := by omega
      subst e1
      subst e2
      subst e3
      simp
    · have hm : max i (max o k) ≤ max i (max o k) * max i (max o k) := Nat.le_mul_of_pos_left _ h
      have a := Nat.mul_le_mul hk
        (show 2 * 2 + 2 * (i + k) + 1 ≤ 2 * 2 + 2 * (max i (max o k) + max i (max o k)) + 1 by omega)
      have b := Nat.mul_le_mul ho (show i + k ≤ max i (max o k) + max i (max o k) by omega)
      nlinarith
  refine le_trans (Nat.mul_le_mul h1 (le_refl _)) ?_
  refine le_trans (Nat.mul_le_mul le_rfl hmax) ?_
  rcases Nat.lt_or_ge (max i (max o k)) 2 with h | h
  · rcases Nat.eq_zero_or_pos (max i (max o k)) with h0 | hp
    · rw [h0]; norm_num
    · have h1' : max i (max o k) = 1 := by omega
      rw [h1']; norm_num
  · exact pow5_bound h

/-- A program with at most `k` instructions is constructed when, from every
store holding its blueprint, the emitter writes its image within `emitTime`
and touches no other cell. -/
def Constructed [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I]
    [Emit.Enum O] (c : Net I O) (k : ℕ) : Prop :=
  ∀ s : Store (Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
    (∀ x, s (.inl x) = blueprint index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) →
    ∃ s' t, Runs (emitter index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ emitTime (Fintype.card I) (Fintype.card O) k ∧
      (∀ y, s' (.inr y) = image k c y) ∧ ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z

/-- Every program of at most `k` instructions is constructed within the time
of `k`. -/
theorem constructed_of_size [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I]
    [Emit.Enum O] (c : Net I O) (k : ℕ) (hk : c.ops.length ≤ k) : Constructed c k := by
  intro s hs
  obtain ⟨s', t, run, ht, val, keep⟩ :=
    cell_emit c k _ _ index (fun i => index_lt i) index_injective hk (Nat.le_pow_clog (by omega) k) s hs
  rw [atom_count] at ht
  refine ⟨s', t, run, ht.trans (Nat.mul_le_mul le_rfl (max_le (by omega) (by omega))), val, keep⟩

/-- A constructed program is determined by the cells the emitter writes:
no other program of at most `k` instructions has that image. -/
theorem constructed_unique [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I]
    [Emit.Enum O] {c : Net I O} {k : ℕ} (h : Constructed c k) (hk : c.ops.length ≤ k)
    (s : Store (Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
    (hs : ∀ x, s (.inl x) = blueprint index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) :
    ∃ s' : Store (Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)),
      (∀ y, s' (.inr y) = image k c y) ∧
      ∀ d : Net I O, d.ops.length ≤ k → image k d = (fun y => s' (.inr y)) → d = c := by
  obtain ⟨s', t, _, _, val, _⟩ := h s hs
  refine ⟨s', val, fun d hd hval => loaded_unique hk hd val fun y => (congrFun hval y).symm⟩

/-- The construction time in closed form: the fifth power of the largest of
the two dimensions and the instruction bound, plus two. -/
theorem Constructed.fifth [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] [Emit.Enum I]
    [Emit.Enum O] {c : Net I O} {k : ℕ} (h : Constructed c k)
    (s : Store (Room I O k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)))
    (hs : ∀ x, s (.inl x) = blueprint index c k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k) x) :
    ∃ s' t, Runs (emitter index k (Nat.clog 2 (Fintype.card I)) (Nat.clog 2 k)) s s' t ∧
      t ≤ (max (Fintype.card I) (max (Fintype.card O) k) + 2) ^ 5 ∧
      (∀ y, s' (.inr y) = image k c y) ∧ ∀ z, (∀ y, z ≠ Sum.inr y) → s' z = s z := by
  obtain ⟨s', t, run, ht, val, keep⟩ := h s hs
  exact ⟨s', t, run, ht.trans (emitTime_le _ _ _), val, keep⟩

section Engines
variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

section Dep
set_option synthInstance.maxSize 4096

/-- The equality decisions of the input and output types of the generated
programs, each named once. -/
instance (b : ℕ) : DecidableEq (Address V I b) := by infer_instance

instance (b k a : ℕ) : DecidableEq (CandPin V I b k a) := by infer_instance

instance (b : ℕ) : DecidableEq (Emit.Inlet V I b) := by infer_instance

instance (b : ℕ) : DecidableEq (Emit.Outlet V I b) := by infer_instance

instance (b : ℕ) : DecidableEq (Chip.Port V I b) := by infer_instance

instance : DecidableEq (Guard.Port V I) := by infer_instance

end Dep

/-- The candidate test is constructed within the time of its gate bound. -/
theorem constructed_cand (b k a : ℕ) :
    Constructed (candNet V I b k a) (candCost (Fintype.card V) k a b) :=
  constructed_of_size _ _ (cand_size V I b k a)

omit [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
/-- The inputs of the candidate test: the instance, the positions and the types. -/
lemma card_candPin (b k a : ℕ) :
    Fintype.card (CandPin V I b k a) =
      inputBits (Fintype.card V) (Fintype.card I) b + (k * Fintype.card V + k * a) := by
  simp [CandPin, inputBits, Fintype.card_sum, Fintype.card_prod]

omit [Emit.Enum V] [DecidableEq V] in
/-- The outputs of the candidate test: the set, the distinctness and the cleanness. -/
lemma card_candOut : Fintype.card (CandOut V) = Fintype.card V + 2 := by
  simp [CandOut]

/-- The fixed-map engine is constructed within the time of its gate bound. -/
theorem constructed_typed {T : Type} [DecidableEq T] (r : V → T) (b : ℕ) :
    Constructed (typedNet V I r b) (gOracleCost (Fintype.card V) (typedCost (Fintype.card V) b)) :=
  constructed_of_size _ _ (typed_size V I r b)

/-- The matcher's output lanes. -/
instance (b : ℕ) : DecidableEq (Circuit.Lane (Chip.width (Fintype.card V) (b+1))) := by
  infer_instance

/-- The walk oracle, the generated bank, is constructed within the time of its
gate bound. -/
theorem constructed_oracle (b L : ℕ) :
    Constructed (oracleNet V I b L) (obstructionGates (Fintype.card V) (Fintype.card I) b L) :=
  constructed_of_size _ _ (oracle_size b L)

/-- The detector is constructed within the time of its gate bound. -/
theorem constructed_detect (b : ℕ) :
    Constructed (detectNet V I b) (Fintype.card (V × V) * testCost (Fintype.card I) b) :=
  constructed_of_size _ _ (detectProgram V I b).size

/-- The interface circuit is constructed within the time of its gate bound. -/
theorem constructed_wiring (b : ℕ) :
    Constructed (Emit.wiring V I b) (Fintype.card (Emit.Outlet V I b) * 6) :=
  constructed_of_size _ _ (Emit.wiringProgram V I b).size

/-- The matcher is constructed within the time of its gate bound. -/
theorem constructed_match (b : ℕ) :
    Constructed (Chip.matchNet V I b) (Chip.matchGates (Fintype.card V) (Fintype.card I) b) :=
  constructed_of_size _ _ (Chip.match_size (b := b))

/-- The guard is constructed within the time of its instruction count. -/
theorem constructed_guard (L : ℕ) :
    Constructed (Guard.guardNet V I L) ((Guard.guardProgram V I L).net.ops.length) :=
  constructed_of_size _ _ le_rfl

end Engines

section Programs
variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

section Units
set_option synthInstance.maxSize 4096

/-- The instruction bound of the sum program at width `b`: the sum program of
one lane for each of the `b+2` lanes. -/
def sumSize (b : ℕ) : ℕ := (b + 2) * sumCost b

/-- The instruction bound of the minimum program at width `b`. -/
def minSize (b : ℕ) : ℕ := (b + 2) * minCost b

/-- The instruction bound of the selection step on `n` labels: the zero test
and the decremented demand, the supply test and the inclusion mask, one per
label, and three joining gates. -/
def stepSize (n : ℕ) : ℕ := 4 * n + 3

lemma card_lane (b : ℕ) : Fintype.card (Lane b) = b + 2 := by simp [Lane, Fintype.card_option]

/-- The sum program keeps its instruction bound. -/
lemma plus_size (b : ℕ) : (plusNet b).ops.length ≤ sumSize b :=
  (make (I := Lane b) _ (sum_output (leftBits b) (rightBits b))).size.trans (by
    rw [card_lane]; exact le_rfl)

/-- The minimum program keeps its instruction bound. -/
lemma least_size (b : ℕ) : (leastNet b).ops.length ≤ minSize b :=
  (make (I := Lane b) _ (min_bit (leftBits b) (rightBits b))).size.trans (by
    rw [card_lane]; exact le_rfl)

/-- The sum program is constructed within the time of its instruction bound. -/
theorem constructed_plus (b : ℕ) : Constructed (plusNet b) (sumSize b) :=
  constructed_of_size _ _ (plus_size b)

/-- The minimum program is constructed within the time of its instruction bound. -/
theorem constructed_least (b : ℕ) : Constructed (leastNet b) (minSize b) :=
  constructed_of_size _ _ (least_size b)

/-- Both arithmetic programs of any arithmetic pair at width `b`, the three
pairs of a kit included, are constructed within the time of their common
bound `scalarGates b`. -/
theorem constructed_arithmetic (b : ℕ) (c : Arithmetic b) :
    Constructed c.plus (scalarGates b) ∧ Constructed c.least (scalarGates b) :=
  ⟨constructed_of_size _ _ c.addSize, constructed_of_size _ _ c.minSize⟩

omit [Emit.Enum V] [DecidableEq V] in
/-- The inputs of the selection step: two masks, the demand and the supply. -/
lemma card_port : Fintype.card (Pick.Port V) = 4 * Fintype.card V + 1 := by
  simp only [Pick.Port, Fintype.card_sum, Fintype.card_fin]
  omega

omit [Emit.Enum V] [DecidableEq V] in
/-- The outputs of the selection step: two flags, the inclusion mask and the
decremented demand. -/
lemma card_out : Fintype.card (Pick.Out V) = 2 * Fintype.card V + 2 := by
  simp only [Pick.Out, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The selection step is constructed within the time of its instruction bound. -/
theorem constructed_step :
    Constructed (Pick.stepProgram V).net (stepSize (Fintype.card V)) :=
  constructed_of_size _ _ (Pick.stepProgram V).size

end Units

section Guess
set_option synthInstance.maxSize 4096

-- The guess cells are a finite indexed type for the construction model.
open scoped Circuit.GuessSlot

/-- The equality decision of the inputs of the guess engine: the data, the
guess cells and the retained set. -/
scoped instance (b a : ℕ) : DecidableEq ((Address V I b ⊕ GuessSlot V a) ⊕ V) := by
  infer_instance

/-- The guess engine is constructed within the time of its gate bound. -/
theorem constructed_guess (b a : ℕ) :
    Constructed (guessNet V I b a) (gOracleCost (Fintype.card V) (guessCost (Fintype.card V) a b)) :=
  constructed_of_size _ _ (guess_size V I b a)

omit [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
/-- The inputs of the guess engine: the data, the `2n + a(n²+1)` guess cells
and the `n` cells of the retained set. -/
lemma card_guessPin (b a : ℕ) :
    Fintype.card ((Address V I b ⊕ GuessSlot V a) ⊕ V) =
      inputBits (Fintype.card V) (Fintype.card I) b +
        (2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1)) + Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_sum, GuessSlot.card, fields_count]

end Guess

end Programs

end ATSPCore.Build
