import MathProofs.ATSPCore.Masks
import MathProofs.ATSPCore.ArithmeticCode
import MathProofs.ATSPCore.GuardCode

/-! A dimension-dependent library of shared Boolean instructions.
Only the data ports change between branches. The table of paths is
handled separately so no cut-dependent code is stored here. The guard
and the three arithmetic pairs are the generated programs. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def money (n b : ℕ) := Chip.width n (b+1)
def outWidth (n b : ℕ) := combinedWidth n b

structure Job (V I : Type) (b : ℕ) where
  N : Network V I
  bound : Bounded N (2^b)

def Job.data (j : Job V I b) : Instance V I (b+1) :=
  ⟨j.N,j.N.price,fun u v => Chip.fit_of_bound (j.bound.2 u v).1,
   fun u i => Chip.fit_of_bound ((j.bound.2 u u).2 i).1,
   fun i v => Chip.fit_of_bound ((j.bound.2 v v).2 i).2⟩

structure Kit (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) where
  labels : Emit.Order V
  ports : Emit.Order I
  test : Net (Guard.Port V I) Bool
  matchNet : Chip.Matcher V I b
  small : Arithmetic (money (Fintype.card V) b)
  path : Arithmetic (pathWidth (Fintype.card V) b)
  big : Arithmetic (outWidth (Fintype.card V) b)
  generated : small = Emit.arithmetic _ ∧ path = Emit.arithmetic _ ∧ big = Emit.arithmetic _ ∧
    test = Emit.guardNet labels ports
  guards : ∀ d : Guard.Guess V I L,
    let r := fire test (Guard.input d)
    (r.value false = true ↔ Stream.treeTest d.P d.A d.W d.B) ∧
    (r.value true = true ↔ Stream.linkTest d.P d.A d.W d.B L d.f) ∧
    r.ticks ≤ Guard.guardFee (Fintype.card V) (Fintype.card I) ∧
    r.peak ≤ Guard.guardFee (Fintype.card V) (Fintype.card I)
  matching : ∀ d : Chip.Branch V I b,
    let t := Chip.matchFee (Fintype.card V) (Fintype.card I) b
    Models (fire matchNet (Chip.pins d)) (Chip.optimum d) t t
  bounded : matchNet.ops.length ≤ Chip.matchGates (Fintype.card V) (Fintype.card I) b

/-- Every program of the kit is generated from the two orders, except the
matcher, which is supplied together with its contract. -/
def withMatcher [Fintype V] [Fintype I] (ov : Emit.Order V) (oi : Emit.Order I) (L : ℕ) (net : Chip.Matcher V I b)
    (e : ∀ d : Chip.Branch V I b,
      let t := Chip.matchFee (Fintype.card V) (Fintype.card I) b
      Models (fire net (Chip.pins d)) (Chip.optimum d) t t)
    (h : net.ops.length ≤ Chip.matchGates (Fintype.card V) (Fintype.card I) b) : Kit V I b L :=
  ⟨ov,oi,Emit.guardNet ov oi,net,Emit.arithmetic _,Emit.arithmetic _,Emit.arithmetic _,
    ⟨rfl,rfl,rfl,rfl⟩,Emit.guard_program ov oi L,e,h⟩

theorem toolkit (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
    Nonempty (Kit V I b L) := by
  obtain ⟨net,h,e⟩ := Chip.matching_resources V I b
  exact ⟨withMatcher (Emit.Order.all V) (Emit.Order.all I) L net e h⟩

def filtered (r : Run (Bool → Bool)) (i : Bool) (x : Run (Scalar b)) :=
  r.seq 2 fun f => Run.pre 1 1 (if f i then x else literal b none)

def guardCap (b t p : ℕ) := t+3+(b+2)+p

lemma filtered_ok {r : Run (Bool → Bool)} {i : Bool} {x : Run (Scalar b)} {z : Option ℤ}
    {P : Prop} [Decidable P] (e : r.value i = true ↔ P) (rt : r.ticks ≤ t) (rp : r.peak ≤ t)
    (pos : 1 ≤ w) (ok : P → FitsRun x z w p) :
    FitsRun (filtered r i x) (if P then z else none) w (guardCap b t p) := by
  have g : FitsRun (if r.value i then x else literal b none) (if P then z else none)
      w (b+2+p) := by
    by_cases h : P
    · rw [ite_eq_left (e.mpr h),ite_eq_left h]
      exact (ok h).lift le_rfl (Nat.le_add_left ..)
    rw [ite_eq_right (mt e.mp h),ite_eq_right h]
    exact miss b pos (Nat.le_add_right ..)
  have a : Models _ _ _ _ := g
  have := factor pos (t+3)
  refine ⟨a.value,a.safe,?_,?_⟩
  · simp only [filtered,Run.seq,Run.pre]
    rw [guardCap,add_assoc _ (b+2),mul_add]
    have := a.work
    omega
  simp only [filtered,Run.seq,Run.pre,guardCap]
  have := a.liveBits
  omega

end ATSPCore.Meter
