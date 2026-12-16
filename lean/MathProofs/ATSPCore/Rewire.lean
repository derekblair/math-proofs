import MathProofs.ATSPCore.OrderPorts
import MathProofs.ATSPCore.Ripple
import MathProofs.ATSPCore.FallbackBill

/-! Prepare the direct and factor tables from the original signed fields.
Keep every crossing price unchanged and retain the original matrix separately. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

open Form Meter
variable {V : Type}

abbrev Price (V : Type) (b : ℕ) := V × V × Fin (b+1)
abbrev Inlet (V I : Type) (b : ℕ) := Address V I b ⊕ V ⊕ (V × V) ⊕ Price V b
abbrev Outlet (V I : Type) (b : ℕ) := Address V I (b+1) ⊕ (V × V) ⊕ Price V (b+1)

def extendIndex (i : Fin (b+2)) : Fin (b+1) :=
  ⟨min i.val b,Nat.lt_succ_of_le (min_le_right ..)⟩

def inside (u v : V) : Form (Inlet V I b) :=
  both (port (.inr (.inl u))) (port (.inr (.inl v)))

def original (u v : V) (i : Fin (b+2)) : Form (Inlet V I b) :=
  port (.inl (.inl (u,v,extendIndex i)))

def entry : Address V I (b+1) → Form (Inlet V I b)
  | .inl (u,v,i) =>
    let core := inside u v
    either (both core (port (.inr (.inr (.inr (u,v,extendIndex i))))))
      (both (neg core) (original u v i))
  | .inr (.inl (u,j),none) =>
    both (port (.inr (.inl u))) (port (.inl (.inr (.inl (u,j),none))))
  | .inr (.inr (j,v),none) =>
    both (port (.inr (.inl v))) (port (.inl (.inr (.inr (j,v),none))))
  | .inr (ij,some i) => port (.inl (.inr (ij,some (extendIndex i))))

def connect : Outlet V I b → Form (Inlet V I b)
  | .inl a => entry a
  | .inr (.inl (u,v)) => either (neg (inside u v)) (port (.inr (.inr (.inl (u,v)))))
  | .inr (.inr (u,v,i)) => original u v i

def feed (x : Address V I b → Bool) (s : Mask V) (e : V × V → Bool) (d : Price V b → Bool) :
    Inlet V I b → Bool := Sum.elim x (Sum.elim s (Sum.elim e d))

def unpackData (x : Outlet V I b → Bool) : Packet V I b :=
  ⟨fun i => x (.inl i),fun u v => x (.inr (.inl (u,v)))⟩

def unpackPrices (x : Outlet V I b → Bool) : MatrixBits V b :=
  fun u v i => x (.inr (.inr (u,v,i)))

theorem entry_size (i : Address V I (b+1)) : (entry (b := b) i).size ≤ 6 := by
  rcases i with (⟨u,v,i⟩|⟨(p|p),(_|_)⟩) <;>
    simp [entry,inside,original,both,either,neg,size]

theorem connect_size (o : Outlet V I b) : (connect o).size ≤ 6 := by
  rcases o with i|⟨u,v⟩|⟨u,v,j⟩
  · exact entry_size i
  · simp [connect,inside,both,either,neg,size]
  exact Nat.zero_le _

variable [Fintype V] [Fintype I]
def addressOrder (a : Order V) (d : Order I) (b : ℕ) : Order (Address V I b) :=
  (a.pairs (a.pairs (.indices (b+1)))).sum
    (((a.pairs d).sum (d.pairs a)).pairs (Order.indices (b+1)).option)

def outputOrder (a : Order V) (d : Order I) (b : ℕ) : Order (Outlet V I b) :=
  (addressOrder a d (b+1)).sum ((a.pairs a).sum (a.pairs (a.pairs (.indices (b+2)))))

def outletCount (n a b : ℕ) := inputBits n a (b+1)+(n*n+n*(n*(b+2)))
def inletCount (n a b : ℕ) := inputBits n a b+(n+(n*n+n*(n*(b+1))))
def prep (n a b : ℕ) := 7*outletCount n a b

local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

theorem out_count : Fintype.card (Outlet V I b) = outletCount N₀ A₀ b := by
  simp only [Outlet,Price,outletCount,Fintype.card_sum,inputBits,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]

theorem in_count : Fintype.card (Inlet V I b) = inletCount N₀ A₀ b := by
  simp only [Inlet,Price,inletCount,Fintype.card_sum,inputBits,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]

set_option synthInstance.maxSize 256
variable [DecidableEq V] [DecidableEq I]
def wiring (a : Order V) (d : Order I) (b : ℕ) : Net (Inlet V I b) (Outlet V I b) :=
  assemble connect (outputOrder a d b).items

theorem wired (a : Order V) (d : Order I) (x : Inlet V I b → Bool) :
    (wiring a d b).run x = fun i => (connect i).val x :=
  funext fun i => run connect _ (outputOrder a d b).full x i

theorem wiring_length (a : Order V) (d : Order I) (b : ℕ) :
    (wiring a d b).ops.length + Fintype.card (Outlet V I b) ≤ prep N₀ A₀ b := by
  have h := count (outputOrder a d b).items connect_size
  rw [Order.count,out_count] at h
  rw [out_count,prep,wiring]
  omega

end ATSPCore.Emit
