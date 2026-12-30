import MathProofs.DyadicRank.StoredIndexForest
import MathProofs.DyadicRank.StoredPortsView

/-! A view keeps the sorted-list interface. Both membership interfaces
now follow absolute pointers from the given roots. Pair identifiers
concatenate the row bits below the target bits. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Route (Panel Input height)
open StoredFlat (pairs trees)
open StoredTrie (Image node probe probe_spec)
open StoredPorts (View view)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A e u v : ℕ} {m : Bank} {P : Panel n}

def present (A : ℕ) (m : Bank) (u : ℕ) (x : Fin n) := probe A m (height n) x.val u

def edge (A : ℕ) (m : Bank) (v : ℕ) (x y : Fin n) :=
  probe A m (height n+height n) (x.val+2^height n*y.val) v

theorem present_spec (hu : Image A e m (StoredFlat.mask P) u) (x : Fin n) :
    (present A m u x).1 = (Route.fetch P x).1.isSome ∧
      (present A m u x).2 ≤ (StoredStream.width n+1)*node A := by
  obtain ⟨he,hc⟩ := probe_spec hu (height n) x.val
  exact ⟨he.trans (StoredFlat.mask_eq P x),hc⟩

theorem edge_spec (hv : Image A e m (pairs P) v) (x y : Fin n) :
    (edge A m v x y).1 = Route.member (Route.row P x) y ∧
      (edge A m v x y).2 ≤ StoredStream.readRate n * node A := by
  obtain ⟨he,hc⟩ := probe_spec hv (height n+height n) (x.val+2^height n*y.val)
  have h : height n+height n+1 ≤ 2*(height n+1) := by omega
  exact ⟨he.trans (StoredFlat.pairs_eq P x y),hc.trans (Nat.mul_le_mul_right _ h)⟩

def decode (A : ℕ) (m : Bank) : List (Input n) → List ℕ → List (View n)
  | L::ls, u::v::rs =>
    ⟨L,fun x => (present A m u x).1,fun x y => if (edge A m v x y).1 then 1 else 0⟩ ::
      decode A m ls rs
  | _, _ => []

theorem decode_eq (ps : List (Panel n)) {rs : List ℕ}
    (hi : List.Forall₂ (Image A e m) (ps.flatMap trees) rs) :
    decode A m (ps.map Route.keys) rs = ps.map view := by
  induction ps generalizing rs with
  | nil => cases rs <;> rfl
  | cons P ps ih =>
    rw [List.flatMap_cons,trees,List.cons_append,List.cons_append,List.nil_append] at hi
    cases hi with
    | cons hu ht =>
      cases ht with
      | cons hv ht =>
        simp only [List.map_cons,decode,ih ht,view,(present_spec hu _).1,(edge_spec hv _ _).1]
        rfl

end DyadicRank.StoredIndex
