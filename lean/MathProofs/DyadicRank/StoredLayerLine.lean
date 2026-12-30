import MathProofs.DyadicRank.StoredLayerRate

/-! A serial composition exports the base of its final table. It
also returns the exclusive allocation cursor. The output width is
carried on the left of the fee inequality for the next installation. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout Net)
open StoredNumber (Reg)
open StoredSink (State drain)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I O : Type} [Layout I] [Layout O] {n p k t : ℕ}

abbrev span (I : Type) [Layout I] := Layout.width (X := I)

structure Result (t : ℕ) where
  mem : Bank
  sink : State t
  base : ℕ
  next : ℕ
  fee : ℕ

structure Spec (a : Net I O) (r A j D s : ℕ) (f : I → Reg n p k)
    (m : Bank) (x : State t) (z : Result t) : Prop where
  edit : Window j (top j n p k D) m z.mem
  sound : ∀ u, drain A (a.emit k s f u) x = drain A u z.sink
  names : ∀ o, z.base+(Layout.number o).val = s+a.pos o
  fits : z.base+span O ≤ z.next
  cursor : z.next = s+a.cost
  budget : z.fee+span O*rate j n p k D ≤ (span I+2*a.cost+r)*rate j n p k D

structure Line (a : Net I O) (r : ℕ) where
  width : span O ≤ a.cost
  pass : {n p k t : ℕ} → (A j D s : ℕ) → (f : I → Reg n p k) → (m : Bank) →
    (x : State t) → top j n p k D ≤ m.size → span I ≤ D → a.cost ≤ D →
    s+a.cost ≤ k+1 → {z : Result t // Spec a r A j D s f m x z}

end DyadicRank.StoredLayer
