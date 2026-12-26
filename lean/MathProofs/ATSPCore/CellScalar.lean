import MathProofs.ATSPCore.CellNet
import MathProofs.ATSPCore.Unit

/-! Signed scalars on cells. A scalar occupies one cell per lane. A unit of the
arithmetic runs its instruction list on two operand blocks and copies its lanes into
a third block, so the result block holds the packed value whenever the operands are
packed and in range. -/
namespace ATSPCore.Cells
open Circuit

/-- The lanes of a scalar: the presence lane, then the digits. -/
def lanes (b : ℕ) : List (Circuit.Lane b) := none :: (List.finRange (b+1)).map some

lemma mem_lanes {b : ℕ} (l : Circuit.Lane b) : l ∈ lanes b := by
  cases l with
  | none => exact List.mem_cons_self ..
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

lemma lanes_nodup (b : ℕ) : (lanes b).Nodup :=
  List.nodup_cons.mpr ⟨by simp,List.Nodup.map (Option.some_injective _) (List.nodup_finRange _)⟩

@[simp] lemma lanes_length (b : ℕ) : (lanes b).length = b+2 := by simp [lanes]

lemma packed_none (b : ℕ) : packed b none = fun _ => false := by
  funext l
  cases l with
  | none => rfl
  | some i => simp [packed,digit_zero]

variable {A : Type} {b : ℕ}

/-- Run a unit on the operand blocks `x` and `y` and copy its lanes into `out`. -/
def unitCmd (zero : A) (reg : ℕ → A) (c : UnitNet b) (x y out : Circuit.Lane b → A) : Cmd A :=
  netCmd zero (Sum.elim x y) reg c (lanes b) out

/-- Copy a scalar block. -/
def copyScalar (x out : Circuit.Lane b → A) : Cmd A := each (lanes b) fun l => copy (x l) (out l)

/-- Clear a scalar block: the absent value. -/
def clearScalar (out : Circuit.Lane b → A) : Cmd A := each (lanes b) fun l => put false (out l)

@[simp] lemma size_unit (zero : A) (reg : ℕ → A) (c : UnitNet b) (x y out : Circuit.Lane b → A) :
    (unitCmd zero reg c x y out).size = 2*c.ops.length + 2*(b+2) + 3 := by
  simp only [unitCmd,netCmd,Cmd.size,size_tape,copy,size_each_gate,lanes_length]
  omega

@[simp] lemma size_copyScalar (x out : Circuit.Lane b → A) :
    (copyScalar x out).size = 2*(b+2)+1 := by
  simp only [copyScalar,copy,size_each_gate,lanes_length]

@[simp] lemma size_clearScalar (out : Circuit.Lane b → A) :
    (clearScalar out).size = 2*(b+2)+1 := by
  simp only [clearScalar,put,size_each_gate,lanes_length]

lemma uses_unit {Q : A → Prop} {zero : A} {reg : ℕ → A} {c : UnitNet b}
    {x y out : Circuit.Lane b → A} (hz : Q zero) (hr : ∀ t < c.ops.length, Q (reg t))
    (hx : ∀ l, Q (x l)) (hy : ∀ l, Q (y l)) (ho : ∀ l, Q (out l)) :
    (unitCmd zero reg c x y out).Uses Q :=
  uses_net hz (fun i => by cases i with | inl i => exact hx i | inr i => exact hy i) hr ho

lemma uses_copyScalar {Q : A → Prop} {x out : Circuit.Lane b → A} (hx : ∀ l, Q (x l))
    (ho : ∀ l, Q (out l)) : (copyScalar x out).Uses Q :=
  uses_each.mpr fun l _ => ⟨hx l,hx l,ho l⟩

lemma uses_clearScalar {Q : A → Prop} {out : Circuit.Lane b → A} (ho : ∀ l, Q (out l)) :
    (clearScalar out).Uses Q :=
  uses_each.mpr fun l _ => ⟨ho l,ho l,ho l⟩

variable [DecidableEq A]

lemma mem_writes_unit {zero : A} {reg : ℕ → A} {c : UnitNet b} {x y out : Circuit.Lane b → A}
    {z : A} (h : z ∈ (unitCmd zero reg c x y out).writes) :
    (∃ t < c.ops.length, z = reg t) ∨ ∃ l, z = out l := by
  rcases mem_writes_net h with h|⟨l,_,e⟩
  · exact .inl h
  exact .inr ⟨l,e⟩

/-- The unit computes its operation on packed operands in range, in one step per
instruction and per lane. Only the registers and the result block change. -/
theorem unit_run {zero : A} {reg : ℕ → A} {x y out : Circuit.Lane b → A}
    (w : Wiring zero (Sum.elim x y) reg) {c : UnitNet b}
    {f : Option ℤ → Option ℤ → Option ℤ} (perf : Performs c f)
    (oi : ∀ l l', out l = out l' → l = l') (oreg : ∀ l t, out l ≠ reg t)
    (oz : ∀ l, out l ≠ zero) (ox : ∀ l l', out l ≠ x l') (oy : ∀ l l', out l ≠ y l')
    {p q : Option ℤ} (hp : Safe b p) (hq : Safe b q) (s : Store A) (h0 : s zero = false)
    (sx : ∀ l, s (x l) = packed b p l) (sy : ∀ l, s (y l) = packed b q l) :
    ∃ s', Runs (unitCmd zero reg c x y out) s s' (c.ops.length + (b+2)) ∧
      (∀ l, s' (out l) = packed b (f p q) l) ∧
      ∀ z, (∀ t < c.ops.length, reg t ≠ z) → (∀ l, out l ≠ z) → s' z = s z := by
  obtain ⟨s',run,val,keep⟩ := net_run w c (lanes b) out (lanes_nodup b) oi oreg oz
    (fun l i => by cases i with | inl i => exact ox l i | inr i => exact oy l i) s h0
  have e : (fun i => s (Sum.elim x y i)) = Sum.elim (packed b p) (packed b q) := by
    funext i
    cases i with
    | inl i => exact sx i
    | inr i => exact sy i
  have v := perf p q hp hq
  rw [applyNet,fire_exact] at v
  refine ⟨s',run.cast (by simp),fun l => ?_,fun z hr ho => keep z hr fun l _ => ho l⟩
  rw [val l (mem_lanes l)]
  simp only [e]
  exact congrFun v l

/-- Copying a block takes one step per lane. -/
theorem copyScalar_run {x out : Circuit.Lane b → A} (oi : ∀ l l', out l = out l' → l = l')
    (ox : ∀ l l', out l ≠ x l') (s : Store A) :
    ∃ s', Runs (copyScalar x out) s s' (b+2) ∧ (∀ l, s' (out l) = s (x l)) ∧
      ∀ z, (∀ l, out l ≠ z) → s' z = s z := by
  obtain ⟨s',run,val,keep⟩ := each_gates (lanes b) (fun _ a _ => a) x x out (lanes_nodup b)
    (fun l _ l' _ ne => ⟨fun e => ne (oi _ _ e),ox l l',ox l l'⟩) s
  exact ⟨s',run.cast (by simp),fun l => val l (mem_lanes l),
    fun z hz => keep z fun l _ => hz l⟩

/-- Clearing a block writes the absent value in one step per lane. -/
theorem clearScalar_run {out : Circuit.Lane b → A} (oi : ∀ l l', out l = out l' → l = l')
    (s : Store A) :
    ∃ s', Runs (clearScalar out) s s' (b+2) ∧ (∀ l, s' (out l) = packed b none l) ∧
      ∀ z, (∀ l, out l ≠ z) → s' z = s z := by
  obtain ⟨s',run,val,keep⟩ := each_gates (lanes b) (fun _ _ _ => false) out out out
    (lanes_nodup b) (fun l _ l' _ ne => by
      have e : out l ≠ out l' := fun e => ne (oi _ _ e)
      exact ⟨e,e,e⟩) s
  refine ⟨s',run.cast (by simp),fun l => ?_,fun z hz => keep z fun l _ => hz l⟩
  rw [val l (mem_lanes l),packed_none]

end ATSPCore.Cells
