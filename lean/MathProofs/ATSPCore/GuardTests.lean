import MathProofs.ATSPCore.GuardReach
import MathProofs.ATSPCore.Schedule

/-! Two guard bits, including rejection, for every generated setting.
The tree bit does not depend on which setting was supplied. -/
namespace ATSPCore.Guard
open Circuit Finset

def pinFee (n : ℕ) := n*n*10+2
def treeFee (n a : ℕ) := joinFee a + pinFee n + 1
def paidFee (n a : ℕ) := a*(n*2+4)+2
def forcedFee (n a : ℕ) := a*a*(n*(sightFee n+2)+4)+2
def linkFee (n a : ℕ) := (n*3+2)+(paidFee n a+forcedFee n a+1)+1
def guardFee (n a : ℕ) := treeFee n a + linkFee n a + 2

variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
  [DecidableEq V] [DecidableEq I] {L : ℕ}
local notation "n" => Fintype.card V
local notation "a" => Fintype.card I

def proper : Has (G V I L) (pinFee n) (fun d => Proper d.P d.B) :=
  ((every _ fun e : V × V => (pin (I := I) (L := L) e).bin
    (((col e.1).bin (row e.1).neg And).bin ((row e.2).bin (col e.2).neg And) And)
    (fun p q => p → q)).mono (by rw [Fintype.card_prod]; unfold pinFee; omega)).convert
    (by simp [Proper,Parts.exits,Parts.sinks])

def tree : Has (G V I L) (treeFee n a) (fun d => Stream.treeTest d.P d.A d.W d.B) :=
  (connected.bin proper And).convert fun d => by
    simp [Stream.treeTest,small_size d.links,small_size d.pins]

def paid : Has (G V I L) (paidFee n a) (fun d => ∀ i ∈ d.A, ∃ u ∈ d.f.H, d.f.r u = some i) :=
  (every _ fun i => (active (V := V) (I := I) (L := L) i).bin
    (any _ fun u => (fixed u).bin (opt u (some i)) And) (fun p q => p → q)).mono
    (by simp [paidFee])

def forced : Has (G V I L) (forcedFee n a)
    (fun d => ∀ e ∈ d.W, ∃ v ∈ seen d e.1, d.f.r v = some e.2) :=
  (every _ fun e : I × I => (link (V := V) (L := L) e).bin
    (any _ fun v => (sight e.1 v).bin (opt v (some e.2)) And) (fun p q => p → q)).mono
    (by simp [forcedFee])

def links : Has (G V I L) (linkFee n a)
    (fun d => Stream.linkTest d.P d.A d.W d.B L d.f) :=
  let sub := every _ fun v : V => (fixed (I := I) (L := L) v).bin (row v) (fun p q => p → q)
  ((sub.bin (paid.bin forced And) And).mono (by simp [linkFee])).convert fun d => by
    simp only [Stream.linkTest,setting_size d.rows,true_and,seen]
    rfl

/-- The tree bit at `false` and the link bit at `true`. -/
abbrev verdicts (V I : Type) [Fintype V] [Fintype I] (L : ℕ) : Bank (Guess V I L) :=
  Bank.of fun i : Bool => fun d =>
    if i then Stream.linkTest d.P d.A d.W d.B L d.f else Stream.treeTest d.P d.A d.W d.B

def guardProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (L : ℕ) :
    Makes (G V I L) (treeFee (Fintype.card V) (Fintype.card I) +
      linkFee (Fintype.card V) (Fintype.card I)) (verdicts V I L) :=
  (Makes.pair tree links).out fun _ ⟨i,e⟩ => match i, e with
    | false, e => ⟨.inl (),e⟩
    | true, e => ⟨.inr (),e⟩

/-- The guard program for the label and port orders of `Enum`. -/
def guardNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (L : ℕ) : Net (Port V I) Bool :=
  (guardProgram V I L).net

theorem guard_program (d : Guess V I L) :
    let r := fire (guardNet V I L) (input d)
    (r.value false = true ↔ Stream.treeTest d.P d.A d.W d.B) ∧
    (r.value true = true ↔ Stream.linkTest d.P d.A d.W d.B L d.f) ∧
    r.ticks ≤ guardFee (Fintype.card V) (Fintype.card I) ∧
    r.peak ≤ guardFee (Fintype.card V) (Fintype.card I) := by
  dsimp only
  rw [fire_exact,Fintype.card_bool]
  have le := Nat.add_le_add_right (guardProgram V I L).size 2
  exact ⟨(guardProgram V I L).compiled d false,(guardProgram V I L).compiled d true,le,le⟩

end ATSPCore.Guard
