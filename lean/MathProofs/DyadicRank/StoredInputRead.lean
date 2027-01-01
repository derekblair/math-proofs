import MathProofs.DyadicRank.StoredThreadGenerate

/-! The permutation occupies one more terminated row, immediately after
the raw lists. Its cursor uses the width of the whole image. After the
order read, a bitmap may overwrite that row before the raw scan. -/
noncomputable section
namespace DyadicRank.StoredInput
open Batch (bits bits_mono lt_two_pow)
open MomentStream (Encoded Reads line inputCost)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n : ℕ} {N : Input n} {o : Order (Fin n)} {d a : Bank}

def size (n e : ℕ) := MomentStream.size n e + (n+1)*bits n

def width (n e : ℕ) := bits (size n e)

theorem size_le (n e : ℕ) : size n e ≤ StoredThread.space n e := by
  unfold size MomentStream.size StoredThread.space StoredDispatch.space StoredPackets.space
  rw [← Nat.add_mul]
  exact (Nat.mul_le_mul (by omega) (bits_mono (Nat.le_add_right n n))).trans (le_max_right _ _)

theorem order_room (n e : ℕ) : MomentStream.size n e + n ≤ size n e := by
  refine Nat.add_le_add_left ?_ _
  by_cases h : bits n = 0
  · have hn := lt_two_pow n
    rw [h,pow_zero] at hn
    omega
  exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))

def Image (o : Order (Fin n)) (N : Input n) (d : Bank) :=
  Encoded N d ∧ Reads (width n (Arena.entries N)) d (MomentStream.size n (Arena.entries N))
    (line o.vertices [])

theorem preserve {k : ℕ} (h : Encoded N d)
    (hw : Window (MomentStream.size n (Arena.entries N)) k d a) : Encoded N a := by
  apply StoredHead.preserve hw _ h
  rw [MomentStream.length_eq,List.length_finRange,MomentStream.raw_eq,Nat.zero_add]
  exact le_rfl

theorem keep_raw (h : Image o N d)
    (hw : Window (MomentStream.size n (Arena.entries N))
      (MomentStream.size n (Arena.entries N)+n) d a) : Encoded N a :=
  preserve h.1 hw

def read (n e : ℕ) (d : Bank) : List (Fin n) × ℕ :=
  let z := StoredRaw.row n d (n+1) (addr (width n e) (MomentStream.size n e))
  (z.1,z.2.2)

def price (n e : ℕ) := (n+1)*(inputCost (width n e) (bits n)+1)

theorem read_spec (h : Image o N d) :
    read n (Arena.entries N) d = (o.vertices,price n (Arena.entries N)) := by
  have hr := (StoredRaw.row_spec o.vertices [] h.2 (Arena.length_eq o).le).1
  rw [Arena.length_eq o] at hr
  rw [read,hr]
  rfl

end DyadicRank.StoredInput
