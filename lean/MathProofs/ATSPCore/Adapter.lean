import MathProofs.ATSPCore.Prepared
import MathProofs.ATSPCore.DispatchBill

/-! A single ordered program for initial and recovered core inputs. Its
time and peak include copying the original matrix for the small-core case. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

open Emit
variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def prepare (x : Inlet V I b → Bool) :=
  fire (wiring (Order.all V) (Order.all I) b) x

theorem prepare_ok (a : Instance V I b) (S : Finset V) (E : V → V → Prop)
    (D : V → V → ℤ) (ok : ∀ x y, fits (D x y) b) :
    let r := prepare (source a S E D)
    unpackData r.value = (fitted a S E D ok).packet ∧ unpackPrices r.value = prices b a.w ∧
      r.ticks ≤ prep N₀ A₀ b ∧ r.peak ≤ prep N₀ A₀ b := by
  have v : (wiring (Order.all V) (Order.all I) b).run (source a S E D) =
      fun i => (connect i).val (source a S E D) :=
    wired _ _ _
  have le := wiring_length (Order.all V) (Order.all I) b
  simp only [prepare,fire_exact,v]
  exact ⟨prepared_data a S E D ok,prepared_prices a S E D,le,le⟩

def dispatchBits (c : Kit V I b L) (S : Finset V) (x : Inlet V I b → Bool) :=
  (prepare x).seq (prep N₀ A₀ b) fun y => chooseRun c S (unpackPrices y) (unpackData y)

theorem dispatch_bits (c : Kit V I b (cap V L)) (a : Instance V I b) (S : Finset V)
    (E : V → V → Prop) (D : V → V → ℤ) (ok : ∀ x y, fits (D x y) b) :
    let m := (univ \ S).card
    let g := dispatchCap N₀ A₀ b (cap V L) m
    let p := prep N₀ A₀ b
    Models (dispatchBits c S (source a S E D)) (dispatch a.N a.w S L E D)
      (p+scale N₀ S.card m A₀ (cap V L)*g) (p+g) := by
  obtain ⟨r,e,t,u⟩ := prepare_ok a S E D ok
  have h : Models _ _ _ _ := dispatch_ok c S a.w (fun x y => magnitude (a.price x y))
    a.N E D (fitted a S E D ok).bound
  simp only [dispatchBits,Run.seq,r,e]
  exact ⟨h.value,h.safe,Nat.add_le_add t h.work,
    max_le (u.trans (Nat.le_add_right ..)) (Nat.add_le_add_left h.liveBits _)⟩

end ATSPCore.Meter
