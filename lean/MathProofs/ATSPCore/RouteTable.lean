import MathProofs.ATSPCore.MatchBill

/-! Construct all tagged path transitions from pins, direct flags
and signed prices. The state layout is fixed for a physical cut. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Packing
open scoped Classical

variable {V I : Type} {b B : ℕ}

structure Roads (V I : Type) (b : ℕ) where
  N : Network V I
  pins : Finset (V × V)
  rate : Bounded N (2^b)

abbrev RoadPort (V : Type) (b : ℕ) := V × V × (Bool ⊕ Fin (b+2))

def roadInput (d : Roads V I b) : RoadPort V b → Bool
  | (x,y,.inl false) => decide (d.N.direct x y)
  | (x,y,.inl true) => decide ((x,y) ∈ d.pins)
  | (x,y,.inr i) => decide (digit (d.N.price x y) i)

abbrev roadBank (V I : Type) (b : ℕ) := given (roadInput (V := V) (I := I) (b := b))

def roadValue (x y : V) : WordBits (roadBank V I b) 0 (B+1) (fun d => d.N.price x y) := by
  apply read_signed (w := b+1) (fun d => Chip.fit_of_bound (d.rate.2 x y).1)
  intro i hi
  exact ⟨(x,y,.inr ⟨i,Nat.lt_succ_of_le hi⟩),by ext; simp [roadInput]⟩

def testStep (n : ℕ) := 0+(1+(n*(2+2)+2)+1+1+1)+1
def writeStep (n : ℕ) := 2*testStep n+6

variable [Fintype V] [Emit.Enum V] {es : List V} {Q : Finset V}
local notation "n" => Fintype.card V

def roadCheck (x y s : V) (l : List (V × V)) (T : Finset V) (z : State es Q) :
    Has (roadBank V I b) (testStep n) (fun d =>
      d.N.direct x y ∧ (y ∈ T → Pair d.pins s y) ∧ z.val = advance T s y l) := by
  have dir : Has (roadBank V I b) 0 (fun d => d.N.direct x y) :=
    Has.input ⟨(x,y,.inl false),by ext; simp [roadInput]⟩
  have pin (t : V) : Has (roadBank V I b) 0 (fun d => (s,t) ∈ d.pins) :=
    Has.input ⟨(s,t,.inl true),by ext; simp [roadInput]⟩
  have g := every _ (fun t => (pin t).bin (Has.lit _ (y = t)) (fun p q => p → q))
  exact dir.bin (((Has.lit _ (y ∈ T)).bin g (fun p q => p → q)).bin
    (Has.lit _ (z.val = advance T s y l)) And) And

def transitionBit (T : Finset V) (q : State es Q) (y : V) (z : State es Q) (i : Lane B) :
    Has (roadBank V I b) (writeStep n) (fun d =>
      encodeStep B (step d.N T d.pins) q y z i = true) := by
  simp only [encodeStep,step]
  cases q.val with
  | nil =>
    exact (Has.lit _ (packed B none i = true)).mono (by unfold writeStep; omega)
  | cons e l =>
    obtain ⟨s,x⟩ := e
    have yes : Has (roadBank V I b) 1 (fun d => packed B (some (d.N.price x y)) i = true) := by
      cases i with
      | none => exact Has.lit _ (true = true)
      | some i =>
        have h := roadValue (I := I) (b := b) (B := B) x y i i.isLt
        exact (h.mono (Nat.le_succ _)).convert (by simp [packed])
    have g := Chip.mux (roadCheck x y s l T z) yes (Has.lit _ (packed B none i = true))
    refine (g.mono (show _ ≤ writeStep n by unfold writeStep; omega)).convert ?_
    intro d
    dsimp only
    split_ifs <;> rfl

end ATSPCore.Circuit
