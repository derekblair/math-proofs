import MathProofs.DyadicRank.StoredLinkedRows
import MathProofs.DyadicRank.StoredInputImage

/-! The order follows the last graph head. Switch the output cursor
to the combined width at this boundary. The input bank may contain
shared suffixes and the packet bank need not be cleared. -/
noncomputable section
namespace DyadicRank.StoredLinked
open MomentStream (raw_eq)
open Route (Input)
open StoredPath (Chain link)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
variable {A n : ℕ} {o : Order (Fin n)} {N : Input n} {m d : Bank}

structure Image (A : ℕ) (o : Order (Fin n)) (N : Input n) (m : Bank) : Prop where
  room : (n+1)*A ≤ m.size
  fits : (n+1)*A < 2^A
  graph : Heads A m N 0 (List.finRange n)
  order : Chain A (source m) o.vertices (load A (n*A) m).val

def extra (A n e : ℕ) := (n+1)*header A+(e+n)*link A

def write (A n e : ℕ) (m d : Bank) : Bank × ℕ :=
  let t := rows A n e m n 0 (d,addr (MomentStream.width n e) 0,0)
  let c := addr (StoredInput.width n e) (MomentStream.size n e)
  let z := openRow A n n m t.1 (t.2.1,c,t.2.2.2)
  (z.2.1,z.2.2.2)

theorem write_eq (h : Image A o N m) (d : Bank) :
    let z := StoredInput.write o N d
    write A n (Arena.entries N) m d = (z.1,z.2+extra A n (Arena.entries N)) := by
  have ha := h.fits
  rw [Nat.succ_mul] at ha
  have hg : 0+(List.finRange n).length*A < 2^A := by rw [List.length_finRange]; omega
  have ht := rows_eq h.graph (raw_eq N).le hg (d,addr (MomentStream.width n (Arena.entries N)) 0,0)
  have hu := openRow_eq (B := StoredInput.width n (Arena.entries N))
    h.order (Arena.length_eq o).le ha
  simp only [List.length_finRange,Nat.zero_add,raw_eq] at ht
  simp only [write,ht,hu,Arena.length_eq,feed,StoredInput.write,StoredRaw.write]
  refine Prod.ext rfl ?_
  rw [extra,Nat.succ_mul n (header A),Nat.add_mul (Arena.entries N) n (link A)]
  omega

theorem write_spec (h : Image A o N m) (hd : StoredInput.size n (Arena.entries N) ≤ d.size) :
    let e := Arena.entries N
    let z := write A n e m d
    Window 0 (StoredInput.size n e) d z.1 ∧ StoredInput.Image o N z.1 ∧
      z.2 = StoredInput.stamp n e + extra A n e := by
  obtain ⟨hw,hi,hc⟩ := StoredInput.write_spec o N hd
  dsimp only
  rw [write_eq h]
  exact ⟨hw,hi,congrArg (· + extra A n (Arena.entries N)) hc⟩

end DyadicRank.StoredLinked
