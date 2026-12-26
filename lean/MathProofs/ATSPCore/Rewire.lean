import MathProofs.ATSPCore.Ports
import MathProofs.ATSPCore.FallbackBill

/-! Prepare the direct and factor tables from the original signed fields.
Keep every crossing price unchanged and retain the original matrix separately. -/
namespace ATSPCore.Emit
open Circuit Meter
variable {V I : Type} {b : ℕ}

abbrev Price (V : Type) (b : ℕ) := V × V × Fin (b+1)
abbrev Inlet (V I : Type) (b : ℕ) := Address V I b ⊕ V ⊕ (V × V) ⊕ Price V b
abbrev Outlet (V I : Type) (b : ℕ) := Address V I (b+1) ⊕ (V × V) ⊕ Price V (b+1)

def extendIndex (i : Fin (b+2)) : Fin (b+1) :=
  ⟨min i.val b,Nat.lt_succ_of_le (min_le_right ..)⟩

def feed (x : Address V I b → Bool) (s : Mask V) (e : V × V → Bool) (d : Price V b → Bool) :
    Inlet V I b → Bool := Sum.elim x (Sum.elim s (Sum.elim e d))

def unpackData (x : Outlet V I b → Bool) : Packet V I b :=
  ⟨fun i => x (.inl i),fun u v => x (.inr (.inl (u,v)))⟩

def unpackPrices (x : Outlet V I b → Bool) : MatrixBits V b :=
  fun u v i => x (.inr (.inr (u,v,i)))

/-- Both labels are retained. -/
def Inside (x : Inlet V I b → Bool) (u v : V) :=
  x (.inr (.inl u)) = true ∧ x (.inr (.inl v)) = true

/-- The original price bit, with the sign bit repeated. -/
def Original (x : Inlet V I b → Bool) (u v : V) (i : Fin (b+2)) :=
  x (.inl (.inl (u,v,extendIndex i))) = true

/-- The value of every outlet. Inside the retained mask the replacement table is used. -/
def Rewired (x : Inlet V I b → Bool) : Outlet V I b → Prop
  | .inl (.inl (u,v,i)) =>
    (Inside x u v ∧ x (.inr (.inr (.inr (u,v,extendIndex i)))) = true) ∨
      (¬ Inside x u v ∧ Original x u v i)
  | .inl (.inr (.inl (u,j),none)) =>
    x (.inr (.inl u)) = true ∧ x (.inl (.inr (.inl (u,j),none))) = true
  | .inl (.inr (.inr (j,v),none)) =>
    x (.inr (.inl v)) = true ∧ x (.inl (.inr (.inr (j,v),none))) = true
  | .inl (.inr (ij,some i)) => x (.inl (.inr (ij,some (extendIndex i)))) = true
  | .inr (.inl (u,v)) => ¬ Inside x u v ∨ x (.inr (.inr (.inl (u,v)))) = true
  | .inr (.inr (u,v,i)) => Original x u v i

/-- The inlet ports. -/
abbrev inletBank (V I : Type) (b : ℕ) : Bank (Inlet V I b → Bool) := given fun x => x

def pin (p : Inlet V I b) : Has (inletBank V I b) 0 (fun x => x p = true) := Has.input ⟨p,rfl⟩

def inside (u v : V) : Has (inletBank V I b) 1 (fun x => Inside x u v) :=
  (pin (.inr (.inl u))).bin (pin (.inr (.inl v))) And

/-- At most six gates for each outlet. -/
def outlet : (o : Outlet V I b) → Has (inletBank V I b) 6 (fun x => Rewired x o)
  | .inl (.inl (u,v,i)) =>
    ((inside u v).bin (pin (.inr (.inr (.inr (u,v,extendIndex i))))) And).bin
      ((inside u v).neg.bin (pin (.inl (.inl (u,v,extendIndex i)))) And) Or
  | .inl (.inr (.inl (u,j),none)) =>
    ((pin (.inr (.inl u))).bin (pin (.inl (.inr (.inl (u,j),none)))) And).mono (by omega)
  | .inl (.inr (.inr (j,v),none)) =>
    ((pin (.inr (.inl v))).bin (pin (.inl (.inr (.inr (j,v),none)))) And).mono (by omega)
  | .inl (.inr (.inl p,some i)) => (pin (.inl (.inr (.inl p,some (extendIndex i))))).mono (by omega)
  | .inl (.inr (.inr p,some i)) => (pin (.inl (.inr (.inr p,some (extendIndex i))))).mono (by omega)
  | .inr (.inl (u,v)) => ((inside u v).neg.bin (pin (.inr (.inr (.inl (u,v))))) Or).mono (by omega)
  | .inr (.inr (u,v,i)) => (pin (.inl (.inl (u,v,extendIndex i)))).mono (by omega)

def outletCount (n a b : ℕ) := inputBits n a (b+1)+(n*n+n*(n*(b+2)))
def inletCount (n a b : ℕ) := inputBits n a b+(n+(n*n+n*(n*(b+1))))
def prep (n a b : ℕ) := 7*outletCount n a b

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

theorem out_count : Fintype.card (Outlet V I b) = outletCount N₀ A₀ b := by
  simp only [Outlet,Price,outletCount,Fintype.card_sum,inputBits,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin]

theorem in_count : Fintype.card (Inlet V I b) = inletCount N₀ A₀ b := by
  simp only [Inlet,Price,inletCount,Fintype.card_sum,inputBits,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin]

set_option synthInstance.maxSize 256
variable [Enum V] [Enum I] [DecidableEq V] [DecidableEq I]

/-- The rewiring for the label and port orders of `Enum`. -/
def wiringProgram (V I : Type) [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) :
    Makes (inletBank V I b) (Fintype.card (Outlet V I b)*6) (Bank.of fun o x => Rewired x o) :=
  make _ outlet

def wiring (V I : Type) [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) : Net (Inlet V I b) (Outlet V I b) :=
  (wiringProgram V I b).net

theorem wired (x : Inlet V I b → Bool) (o : Outlet V I b) :
    (wiring V I b).run x o = true ↔ Rewired x o :=
  (wiringProgram V I b).compiled x o

theorem wiring_length (V I : Type) [Fintype V] [Fintype I] [Enum V] [Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) :
    (wiring V I b).ops.length + Fintype.card (Outlet V I b) ≤
      prep (Fintype.card V) (Fintype.card I) b := by
  have h : (wiring V I b).ops.length ≤ Fintype.card (Outlet V I b)*6 := (wiringProgram V I b).size
  rw [out_count] at h ⊢
  unfold prep
  omega

end ATSPCore.Emit
