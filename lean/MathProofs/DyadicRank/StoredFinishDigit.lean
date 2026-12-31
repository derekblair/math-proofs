import MathProofs.DyadicRank.StoredFinishMap

/-! One shared shift and inverse for a whole span. The exact scalar
accumulator is a specification only. Physical memory stores its low
word, whose width is justified for every partial product. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open Radix (accumulate)
open Radix.Joint (adjust seed Seed residue)
variable {b k B : ℕ} {qs : List ℕ}

def state (b k B : ℕ) (z : ℤ) (qs : List ℕ) :=
  accumulate b k B (residue z) qs

def word (b k B : ℕ) (z : ℤ) (qs : List ℕ) :=
  narrow k (state b k B z qs).value

theorem valid (z : ℤ) (co : qs.Pairwise Nat.Coprime)
    (hp : ∀ q ∈ qs, Nat.Prime q) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hB : B < 2^k) (hk : qs.prod < 2^k) :
    Radix.Valid b k B (fun p => (z : ZMod p)) qs (state b k B z qs) :=
  Radix.accumulate_spec b k B (fun p => (z : ZMod p)) (residue z) qs co
    (fun p h => ⟨hp p h,hb p h,rfl⟩) hB hk

def update (b k m q : ℕ) (c : Seed) (x : Word k) (y : ℕ) :=
  narrow k (adjust b k m q c ⟨x.val,0,0⟩ (y,0)).value

theorem update_eq (z : ℤ) (q : ℕ) (co : qs.Pairwise Nat.Coprime)
    (hp : ∀ q ∈ qs, Nat.Prime q) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hB : B < 2^k) (hk : qs.prod < 2^k) :
    update b k qs.prod q (seed b k B qs.prod q) (word b k B z qs) (residue z q) =
      word b k B z (q::qs) := by
  have h := valid z co hp hb hB hk
  have hx := h.lt.trans (h.prod.trans_lt hk)
  rw [update,word,narrow_ok _ _ hx,← h.prod]
  rfl

theorem final_eq (z : ℤ) (co : qs.Pairwise Nat.Coprime)
    (hp : ∀ q ∈ qs, Nat.Prime q) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hs : 2*B < qs.prod) (hk : qs.prod < 2^k) (hz : |z| ≤ (B : ℤ)) :
    (StoredBias.encode (bits B) (StoredBias.invert (bits B) B).1
      (word b k B z qs).val).1 = Cache.bias (bits B) z := by
  have h := valid z co hp hb (by omega : B < 2^k) hk
  have hx := h.lt.trans (h.prod.trans_lt hk)
  have he := Radix.recover_spec b k B (fun p => (z : ZMod p)) (residue z) qs co
    (fun p a => ⟨hp p a,hb p a,rfl⟩) hs hk
  have hc := signedCRT_exact qs co (fun p a => (hp p a).ne_zero) B hs
    (fun p => (z : ZMod p)) z hz (fun _ _ => rfl)
  have hy : ((state b k B z qs).value : ℤ)-B = z := by
    rw [Radix.recover,hc] at he
    have ht := congrArg Prod.fst he
    change (Wide.finish k B (state b k B z qs).value).1 = z at ht
    rw [Wide.finish_spec _ _ _ hx (by omega)] at ht
    exact ht
  have hu : (state b k B z qs).value ≤ 2*B := by
    have := (abs_le.mp hz).2
    omega
  rw [word,narrow_ok _ _ hx,StoredBias.encode_spec (lt_two_pow B) hu,hy]

end DyadicRank.StoredFinish
