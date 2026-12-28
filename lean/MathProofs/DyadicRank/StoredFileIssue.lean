import MathProofs.DyadicRank.StoredFileImage
import MathProofs.DyadicRank.StoredBatchPlay

/-! Binary gates fetch both operands before the destination is
touched. Reuse those values in a product frame. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word narrow)
open Batch (bits)
open Tape (Frame)
open Tape.Ram (Record decodeFrame)
open StoredBatch.Packed (port stop peek)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {k A b : ℕ} {d : Bank} {r : Array (Word b)}

def issue (A k q : ℕ) (d : Bank) (v : Record I b) :
    Option (I × (ℕ × ℕ) × Frame I (Word b)) × ℕ :=
  match decodeFrame v with
  | none => (none,0)
  | some (.clear j) => (some (j,(v.fst.val,0),.clear j),0)
  | some (.add j i l) =>
    let x := read A k b d i
    let y := read A k b d l
    (some (j,Bits.plus b q x.1 y.1,.add j i l),x.2+y.2)
  | some (.mul j i l _ _) =>
    let x := read A k b d i
    let y := read A k b d l
    (some (j,Bits.times b q x.1 b y.1,.mul j i l (narrow b x.1) (narrow b y.1)),x.2+y.2)

theorem issue_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q : ℕ) (v : Record I b) :
    (issue A k q d v).1 = Tape.Ram.issue q r v ∧
      (issue A k q d v).2 ≤ 2*port A (Fintype.card I) b := by
  cases he : decodeFrame v with
  | none =>
    simp only [issue,Tape.Ram.issue,he]
    exact ⟨by trivial,Nat.zero_le _⟩
  | some f =>
    cases f <;> simp only [issue,Tape.Ram.issue,he,Tape.Ram.execute,read_eq h ha,two_mul] <;>
      exact ⟨by trivial,by omega⟩

def fetch (I : Type) [Fintype I] (A k b q B l n : ℕ) (d a : Bank) (i : Word (bits n)) :
    Option (I × (ℕ × ℕ) × Frame I (Word b)) × ℕ :=
  let t := peek I b B l n i a
  match t.1 with
  | none => (none,t.2)
  | some v =>
    let z := issue A k q d v
    (z.1,t.2+z.2)

theorem fetch_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q B l n : ℕ) (a : Bank) (i : Word (bits n)) :
    let x := fetch I A k b q B l n d a i
    let y := StoredBatch.Packed.fetch I q B l n r a i
    x.1 = y.1 ∧ x.2 ≤ y.2+2*port A (Fintype.card I) b := by
  cases ht : (peek I b B l n i a).1 with
  | none =>
    simp only [fetch,StoredBatch.Packed.fetch,ht]
    exact ⟨by trivial,Nat.le_add_right _ _⟩
  | some v =>
    obtain ⟨he,hc⟩ := issue_spec h ha q v
    simp only [fetch,StoredBatch.Packed.fetch,ht]
    exact ⟨he,Nat.add_le_add_left hc _⟩

end DyadicRank.StoredFile
