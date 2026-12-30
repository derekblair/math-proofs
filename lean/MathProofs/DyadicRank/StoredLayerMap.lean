import MathProofs.DyadicRank.StoredNumberPorts
import MathProofs.DyadicRank.StoredSinkFormula

/-! Put one physical label in each input slot. Repeated references
may share a target. A map may start in the interior of a dirty bank.
Its price starts with a stream of register names in slot order. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits lt_two_pow)
open StoredNumber (Reg width word labelFee)
open StoredBatch.Packed (port copy_eq)
open MomentPacked (seed_spec view)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p k d j : ℕ} {m : Bank}

def top (j n p k d : ℕ) := j+d*width n p k

def unit (j n p k d : ℕ) := port (bits (top j n p k d)) d (width n p k)

def image (j : ℕ) (f : Fin d → Reg n p k) (m : Bank) :=
  view j d (width n p k) m = fun i => word (f i)

def install (j : ℕ) (f : Fin d → Reg n p k) (m : Bank) :=
  let A := bits (top j n p k d)
  let z := MomentPacked.Cursor.fill A j (fun i => word (f i)) m d
  (z.1,MomentStream.price A z + d*labelFee n p k)

theorem install_spec (f : Fin d → Reg n p k) (hm : top j n p k d ≤ m.size) :
    let z := install j f m
    Window j (top j n p k d) m z.1 ∧ image j f z.1 ∧
      z.2 = d*(unit j n p k d + labelFee n p k) := by
  let g := fun i => word (f i)
  obtain ⟨hw,hv,_⟩ := seed_spec (k := j) (a := m) g hm
  have he := copy_eq (k := j) (n := d) (w := width n p k)
    (lt_two_pow (top j n p k d)) g m d le_rfl
  dsimp only [install]
  rw [he]
  refine ⟨hw,hv,?_⟩
  simp only [MomentStream.price,unit,port]
  ring

end DyadicRank.StoredLayer
