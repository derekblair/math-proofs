import MathProofs.ATSPCore.RecoveryRun
import MathProofs.ATSPCore.Programs

/-! One kit and one search net per capped depth, all chosen before the
parameter bits. Count every program in the family at the same time. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

lemma EncodableIn.pad (h : EncodableIn X n) : ∃ f : X → Fin n → Bool, Function.Injective f := by
  obtain ⟨J,fj,le,code,ec⟩ := h
  let s := Fintype.equivFin J
  let f (x : X) (i : Fin n) := if a : i.val < Fintype.card J then
    code x (s.symm ⟨i.val,a⟩) else false
  have read (x : X) (j : J) : f x ((s j).castLE le) = code x j := by
    simp [f]
  refine ⟨f,fun x y e => ec (funext fun j => ?_)⟩
  rw [← read x j,← read y j,e]

lemma EncodableIn.array {J : Type} [Fintype J] {A : J → Type} (h : ∀ j, EncodableIn (A j) n) :
    EncodableIn (∀ j, A j) (Fintype.card J*n) := by
  choose f e using fun j => (h j).pad
  refine ⟨J × Fin n,inferInstance,by simp [Fintype.card_prod],fun x i => f i.1 (x i.1) i.2,?_⟩
  intro x y eq
  exact funext fun j => e j (funext fun i => congrFun eq (j,i))

def familySize (n a b : ℕ) :=
  let w := inputBits n a b+n
  netSize w (n*n) (lowFee n a b) +
    (n+1)*(netSize w n (obstructionGates n a b n)+programSize n a b)

lemma monotone_gates (h : L ≤ n) (a b : ℕ) :
    obstructionGates n a b L ≤ obstructionGates n a b n := by
  unfold obstructionGates oracleCost gOracleCost gPruneCost cleanCost
  gcongr

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

abbrev Shelf (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :=
  {d : Detector V I b // d.ops.length ≤ lowFee (Fintype.card V) (Fintype.card I) b} ×
    ((i : Fin (Fintype.card V+1)) →
      {c : Engine V I b // c.ops.length ≤ obstructionGates (Fintype.card V) (Fintype.card I) b i.val}
        × Kit V I b i.val)

theorem family_size : EncodableIn (Shelf V I b) (familySize N₀ A₀ b) := by
  have h := nets (Address V I b ⊕ V) (V × V) (lowFee N₀ A₀ b)
  have g := nets (Address V I b ⊕ V) V (obstructionGates N₀ A₀ b N₀)
  rw [Fintype.card_sum,fields_count,Fintype.card_prod] at h
  rw [Fintype.card_sum,fields_count] at g
  unfold familySize
  apply h.pair
  conv => arg 2; rw [← Fintype.card_fin (N₀+1)]
  apply EncodableIn.array
  intro i
  refine (g.via (fun u : {c : Engine V I b // c.ops.length ≤ obstructionGates N₀ A₀ b i.val} =>
      ⟨u.val,u.property.trans (monotone_gates (Nat.le_of_lt_succ i.isLt) _ _)⟩)
    (fun x y e => Subtype.ext (congrArg
      (fun v : {c : Engine V I b // c.ops.length ≤ obstructionGates N₀ A₀ b N₀} => v.val) e))).pair
    program_size

open Emit

def prepCode (n a b : ℕ) := netSize (inletCount n a b) (outletCount n a b) (prep n a b)
def resident (n a b : ℕ) := familySize n a b + prepCode n a b

abbrev Adapter (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :=
  {d : Net (Inlet V I b) (Outlet V I b) //
    d.ops.length ≤ prep (Fintype.card V) (Fintype.card I) b}

theorem adapter_size : EncodableIn (Adapter V I b) (prepCode N₀ A₀ b) := by
  have h := nets (Inlet V I b) (Outlet V I b) (prep N₀ A₀ b)
  rw [in_count,out_count] at h
  exact h

theorem all_code : EncodableIn (Shelf V I b × Adapter V I b) (resident N₀ A₀ b) :=
  family_size.pair adapter_size

def kitFor (s : Shelf V I b) (L : ℕ) : Kit V I b (cap V L) :=
  (s.2 ⟨cap V L,Nat.lt_succ_of_le (by unfold cap; omega)⟩).2

/-- The detector, every search engine, every guard and every matcher are generated
from the gate constructions for the two orders. -/
def Shelf.Generated (s : Shelf V I b) (ov : Order V) (oi : Order I) : Prop :=
  let _ : Enum V := ⟨ov⟩
  let _ : Enum I := ⟨oi⟩
  s.1.val = detectNet V I b ∧ ∀ i, (s.2 i).1.val = oracleNet V I b i.val ∧
    (s.2 i).2.test = Guard.guardNet V I i.val ∧ (s.2 i).2.matchNet = Chip.matchNet V I b

end ATSPCore.Meter
