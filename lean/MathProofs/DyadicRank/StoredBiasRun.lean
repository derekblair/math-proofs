import MathProofs.DyadicRank.StoredBiasFrame

/-! Feed the residue sweep straight to the offset adder. The old
signed run appears only in the proof of the result and the price. -/
noncomputable section
namespace DyadicRank.StoredBias
open Radix.Joint
open Arena (Word)
open Batch (bits lt_two_pow)
variable {I W : Type} [Fintype I] {b k B t H C : ℕ} {qs : List ℕ}
  {f : Feed I W} {w : W} {ok : W → Prop} {z : I → ℤ}

def collect (k B : ℕ) (f : Feed I W) (w : W) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) :=
  let s := sweep (update b k B f) (start I w) h hb ht old
  let a := «seal» (bits B) B s
  (a.1,a.2+delivery b k t (Fintype.card I))

theorem collect_spec (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hc : qs.Pairwise Nat.Coprime) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t)
    (hf : ∀ q ∈ qs, ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩)
    (old : Word (b*t)) :
    let a := collect k B f w h hb ht old
    (∀ i, a.1 i = Cache.bias (bits B) (z i)) ∧
      a.2 + Fintype.card I*(k-(bits B+1)) ≤ limit b k t H C (Fintype.card I)+bits B := by
  let s := sweep (update b k B f) (start I w) h hb ht old
  have hl : bits B+1 ≤ k := by
    cases k with
    | zero => rw [pow_zero] at hk; omega
    | succ j => exact width (hs.trans hk)
  obtain ⟨_,hm,hi⟩ := scan_width (f := f) (z := z) (H := H) (C := C) (b := b)
    hw hc hk (by omega : B < 2^k) (fun q hq => ⟨h q hq,hb q hq,hf q hq⟩)
  have hx (i : I) : (s.slots i).value < 2^k := by
    unfold s
    rw [sweep_eq]
    exact (hi i).1.trans hm
  obtain ⟨he,hcst⟩ := run_spec hw hz hc hs hk h hb ht hf old
  have hu : (Radix.Joint.close k B s).1 = z := he
  obtain ⟨hy,ha⟩ := seal_spec s (lt_two_pow B) hl hx (by rw [hu]; exact hz)
  rw [hu] at hy
  refine ⟨hy,?_⟩
  change («seal» (bits B) B s).2 + delivery b k t (Fintype.card I) + _ ≤ _
  rw [Nat.add_right_comm,ha,Nat.add_right_comm]
  exact Nat.add_le_add_right hcst _

end DyadicRank.StoredBias
