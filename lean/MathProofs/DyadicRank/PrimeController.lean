import MathProofs.DyadicRank.PrimeLoop

/-! The data path for reverse prime delivery. The transition takes
only a cursor, two long words and the current workspace. Its caller
supplies the read-only prime array and the residue computation. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots.Deferred

variable {W : Type} {L k : ℕ}

/-- The screen supplies the end tag. The writer retains only the
array and the next address, which becomes the first reverse cursor. -/
def writeLive : (qs : List ℕ) → (∀ q ∈ qs, q.Prime) →
    Array Entry → Word L → Array Entry × Word L
  | [], _, a, i => (a,i)
  | q::qs, h, a, i =>
    writeLive qs (fun p hp => h p (List.mem_cons_of_mem _ hp))
      (a.push ⟨q,h q List.mem_cons_self⟩) (advance L i.val 1).1

theorem writeLive_eq (b : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (a : Buffer L) :
    writeLive qs h a.data a.pos = ((write b qs h a).data,(write b qs h a).pos) := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) (push b a ⟨q,h q List.mem_cons_self⟩)

def packLive (t : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :=
  writeLive qs h (Array.emptyWithCapacity t) (narrow (cursorWidth t) 0)

theorem packLive_eq (b t : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :
    packLive t qs h = ((pack b t qs h).data,(pack b t qs h).pos) :=
  writeLive_eq b qs h (L := cursorWidth t) ⟨Array.emptyWithCapacity t,narrow _ 0,0⟩

/-- No charge or remaining iteration count is passed to a query. -/
abbrev Query (W : Type) := (q : ℕ) → q.Prime → W → ℕ × W

def unpriced (f : WorkingOracle W) : Query W :=
  fun q hp w =>
    let a := f q hp w
    (a.1.1,a.2)

structure Live (W : Type) (L k : ℕ) where
  pos : Word L
  modulus : Word k
  value : Word k
  work : W

def startLive (k : ℕ) (i : Word L) (w : W) : Live W L k :=
  ⟨i,narrow k 1,narrow k 0,w⟩

/-- Use the two old registers for the digit and both products. The
low bits go straight to the two new registers. -/
def updateLive (b B : ℕ) (ask : Query W) (q : Entry) (j : Word L)
    (s : Live W L k) : Live W L k :=
  let y := ask q.val q.property s.work
  let d := digit b k B s.modulus.val s.value.val q.val y.1
  let a := Wide.multiply k s.modulus.val b d.1
  let x := Bits.adc k s.value.val a.1 0
  let m := Wide.multiply k s.modulus.val (b+1) q.val
  ⟨j,narrow k m.1,narrow k x.1,y.2⟩

def tick (b B : ℕ) (ask : Query W) (a : Array Entry) (s : Live W L k) :
    Option (Live W L k) :=
  match (retreat s.pos).1 with
  | none => none
  | some j => some (updateLive b B ask (fetch a j.val) j s)

variable {b B : ℕ} {ask : Query W} {a : Array Entry} {s u : Live W L k}

theorem tick_zero (b B : ℕ) (ask : Query W) (a : Array Entry) (s : Live W L k)
    (h : s.pos.val = 0) : tick b B ask a s = none := by
  simp only [tick,retreat_zero _ h]

theorem tick_succ (b B : ℕ) (ask : Query W) (a : Array Entry) (s : Live W L k)
    (i : ℕ) (h : s.pos.val = i+1) :
    tick b B ask a s = some (updateLive b B ask (fetch a i) (narrow L i) s) := by
  have hi : i < 2^L := (Nat.lt_succ_self _).trans (h.symm.trans_lt s.pos.isLt)
  simp only [tick,retreat_succ _ i h,narrow_ok _ _ hi]

/-- Even for arbitrary contents the next successful address is
strictly smaller. The stop bit needs no second comparison. -/
theorem tick_decreases (h : tick b B ask a s = some u) : u.pos.val < s.pos.val := by
  cases he : s.pos.val with
  | zero => rw [tick_zero _ _ _ _ _ he] at h; cases h
  | succ i =>
    rw [tick_succ _ _ _ _ _ i he] at h
    have hu := Option.some.inj h
    have hi : i < 2^L := (Nat.lt_succ_self _).trans (he.symm.trans_lt s.pos.isLt)
    rw [← hu]
    exact (narrow_ok L i hi).trans_lt (Nat.lt_succ_self _)

/-- Tail loop on the actual address. The termination argument is
erased, and neither the array length nor a fuel word is needed. -/
def runLive (b B : ℕ) (ask : Query W) (a : Array Entry) (s : Live W L k) : Live W L k :=
  match _h : tick b B ask a s with
  | none => s
  | some v => runLive b B ask a v
termination_by s.pos.val
decreasing_by exact tick_decreases _h

theorem runLive_stop (h : tick b B ask a s = none) : runLive b B ask a s = s := by
  rw [runLive]
  split
  · rfl
  · rename_i v hv
    cases h.symm.trans hv

theorem runLive_next (h : tick b B ask a s = some u) :
    runLive b B ask a s = runLive b B ask a u := by
  rw [runLive]
  split
  · rename_i he
    cases h.symm.trans he
  · rename_i v hv
    exact congrArg (runLive b B ask a) (Option.some.inj (hv.symm.trans h))

/-- Projection from the charged specification, used only in proofs. -/
def projectLive (k : ℕ) (i : Word L) (z : Acc W) : Live W L k :=
  ⟨i,narrow k z.1.1.modulus,narrow k z.1.1.value,z.2⟩

def FitsLive (k : ℕ) (z : Acc W) : Prop :=
  z.1.1.modulus < 2^k ∧ z.1.1.value < 2^k

/-- No cost of the old state, or of this query, affects any new
data field. This local identity needs only the input width bound. -/
theorem updateLive_eq (b B : ℕ) (f : WorkingOracle W) (q : Entry)
    (i j : Word L) (z : Acc W) (hz : FitsLive k z) :
    updateLive b B (unpriced f) q j (projectLive k i z) =
      projectLive k j (consumeOne b k B f q z) := by
  dsimp only [updateLive,projectLive,unpriced,consumeOne,step]
  rw [narrow_ok _ _ hz.1,narrow_ok _ _ hz.2]

end DyadicRank.Radix.PrimeTape
