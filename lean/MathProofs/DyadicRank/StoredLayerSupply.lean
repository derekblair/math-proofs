import MathProofs.DyadicRank.StoredLayerCount

/-! Flatten each input type in its declared order. The consumer
reads an installed label at the number carried by each leaf.
Computing those input numbers is separate from the lookup. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout weight)
open StoredNumber (Reg labelFee backFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Tape (Formula)
open Batch (bits)
variable {I : Type}
section
variable [Layout I] {n p k j : ℕ} {m : Bank} {f : I → Reg n p k}

def ordered (f : I → Reg n p k) :=
  fun i => f ((Layout.number (X := I)).symm i)

def source (h : image j (ordered f) m) (i : I) :=
  (load h (Layout.number i)).1

theorem source_eq (h : image j (ordered f) m) : source h = f := by
  funext i
  simp only [source,load_eq,ordered,Equiv.symm_apply_apply]

end

def overhead (j n p k d : ℕ) (xs : List (Formula I)) :=
  let es := stream xs
  let w := bits (k+1)
  3*(es.length+1)+moves es*w+copies es*(unit j n p k d+backFee n p k)+w

def bound (j n p k d c : ℕ) :=
  let w := bits (k+1)
  d*(unit j n p k d+labelFee n p k) +
    (3*(2*c+1)+c*w+c/2*(unit j n p k d+backFee n p k)+w)

theorem overhead_le (j n p k d : ℕ) (xs : List (Formula I)) :
    d*(unit j n p k d+labelFee n p k)+overhead j n p k d xs ≤ bound j n p k d (weight xs) := by
  obtain ⟨hl,hu,hc⟩ := stream_counts xs
  have hd : copies (stream xs) ≤ weight xs/2 := by omega
  dsimp only [overhead,bound]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ hl)) (Nat.mul_le_mul_right _ hu))
    (Nat.mul_le_mul_right _ hd)) _) _

end DyadicRank.StoredLayer
