import MathProofs.ATSPCore.CellEmit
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

end ATSPCore.Build
