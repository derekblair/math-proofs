import MathProofs.DyadicRank.StoredHitEmit

/-! A single scratch list drives every output row. Each step fetches
a column pointer, adds the row offset and reads one residue word. -/
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load fetch fetch_probes)
variable {A b q k off : ℕ} {m s : Bank}

def readFee (A b : ℕ) := port A A + A + port A b + A + 2*(b+1)

/-- A supplied row offset is relative to each column base. -/
def Cell (A b off : ℕ) (m : Bank) (c : ℕ) (v : ZMod q) :=
  c+off+b ≤ m.size ∧ c+off+b < 2^A ∧ (load b (c+off) m).val = v.val

def readRow (A b q off : ℕ) (m s : Bank) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | h+1, k =>
    let col := fetch A k s
    let a := Bits.adc A col.1.val off 0
    let u := fetch b a.1 m
    let next := Bits.adc A k A 0
    let r := readRow A b q off m s h next.1
    let z := Bits.plus b q u.1.val r.1
    (z.1,port A col.2+a.2+port A u.2+next.2+z.2+r.2)

theorem readRow_spec [NeZero q] (hq : q ≤ 2^b) {cs : List ℕ} {vs : List (ZMod q)}
    (hs : Packed A s k cs) (hk : k+cs.length*A < 2^A)
    (hm : List.Forall₂ (Cell A b off m) cs vs) :
    readRow A b q off m s vs.length k = (vs.sum.val,vs.length*readFee A b) := by
  induction hm generalizing k with
  | nil => simp [readRow]
  | @cons c v cs vs h _ ih =>
    obtain ⟨_,hc,hv⟩ := h
    rw [List.length_cons,Nat.succ_mul] at hk
    obtain ⟨he,ht⟩ := hs
    have ha := Bits.adc_spec A c off 0 (by omega) (by omega) (by decide)
    have hn := Bits.adc_spec A k A 0 (by omega) Nat.lt_two_pow_self (by decide)
    unfold load at he hv
    rw [List.length_cons,List.sum_cons,readRow]
    simp only [he,ha,Nat.add_zero,hv,hn,ih ht (by omega),Bits.plus_spec b hq,fetch_probes]
    rw [Nat.succ_mul vs.length,Nat.add_comm _ (readFee A b)]
    rfl

end DyadicRank.StoredHit
