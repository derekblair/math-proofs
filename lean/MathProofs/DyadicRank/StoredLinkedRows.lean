import MathProofs.DyadicRank.StoredLinkedRow
import MathProofs.DyadicRank.MomentStreamSweep

/-! One word per row head, including empty rows. The next header
address comes from the preceding addition. The scan needs only the
row count and a common bound on the number of occurrences. -/
noncomputable section
namespace DyadicRank.StoredLinked
open MomentStream (line stream raw)
open Route (Input)
open StoredHit (port)
open StoredPath (Heap Chain link)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes load)
variable {A B c e n : ℕ} {m : Bank} {N : Input n} {xs : List (Fin n)}

def source (m : Bank) : Heap := ⟨m.size,m,0⟩

def Heads (A : ℕ) (m : Bank) (N : Input n) : ℕ → List (Fin n) → Prop
  | _, [] => True
  | c, x::xs => Chain A (source m) (N x) (load A c m).val ∧ Heads A m N (c+A) xs

def header (A : ℕ) := StoredTrie.fee A A + 1 + (A+1)

def openRow (A n e : ℕ) (m : Bank) (c : ℕ) (d : Sink B) : ℕ × Sink B :=
  let z := fetch A c m
  let a := Bits.adc A c A 0
  let t := feed ([] : List (Option (Fin n))) (port A z.2+a.2+1) d
  (a.1,walk A n m (e+1) z.1.val t)

theorem openRow_eq (h : Chain A (source m) xs (load A c m).val) (he : xs.length ≤ e)
    (ha : c+A < 2^A) (d : Sink B) :
    openRow A n e m c d = (c+A,feed (line xs []) (header A+xs.length*link A) d) := by
  have hu := Bits.adc_spec A c A 0 (by omega) Nat.lt_two_pow_self (by decide)
  have hw := walk_eq (B := B) h (Nat.lt_succ_of_le he)
  have ht : port A A+A+1+(xs.length*link A+(A+1)) = header A+xs.length*link A := by
    unfold header StoredTrie.fee
    omega
  simp only [source,load] at hw
  simp only [openRow,hu,Nat.add_zero,fetch_probes,hw,feed_append,List.nil_append,ht]

def rows (A n e : ℕ) (m : Bank) : ℕ → ℕ → Sink B → ℕ × Sink B
  | 0, c, d => (c,d)
  | k+1, c, d =>
    let z := openRow A n e m c d
    rows A n e m k z.1 z.2

theorem rows_eq (h : Heads A m N c xs) (he : raw N xs ≤ e) (ha : c+xs.length*A < 2^A)
    (d : Sink B) :
    rows A n e m xs.length c d =
      (c+xs.length*A,feed (stream N xs) (xs.length*header A+raw N xs*link A) d) := by
  induction xs generalizing c d with
  | nil => simp [rows,stream,raw,feed,StoredHead.write]
  | cons x xs ih =>
    have hr : raw N (x::xs) = (N x).length+raw N xs := by
      simp only [raw,List.map_cons,List.sum_cons]
    rw [hr] at he
    rw [List.length_cons,Nat.succ_mul] at ha
    rw [Heads] at h
    have hu := openRow_eq h.1 (by omega : (N x).length ≤ e) (by omega) d
    have hv := ih h.2 (by omega) (by omega)
    have hl : line (N x) [] ++ stream N xs = line (N x) (stream N xs) := by simp [line]
    have hc : c+A+xs.length*A = c+(xs.length+1)*A := by rw [Nat.succ_mul]; omega
    have ht : header A+(N x).length*link A+(xs.length*header A+raw N xs*link A) =
        (xs.length+1)*header A+((N x).length+raw N xs)*link A := by
      rw [Nat.succ_mul,Nat.add_mul]
      omega
    simp only [List.length_cons,rows,hu,hv,feed_append,hl,stream,hc,ht,hr]

end DyadicRank.StoredLinked
