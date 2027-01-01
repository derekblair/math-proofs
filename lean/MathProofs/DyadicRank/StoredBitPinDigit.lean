import MathProofs.DyadicRank.StoredBitPinArray
import MathProofs.DyadicRank.JointDigit
import MathProofs.DyadicRank.Radix

/-! Share the shifted offset, inverse and modulus update across all
pins. A site reads two residues, scales the adjoint by the input,
forms the correction digit and adds the wide multiple. -/
namespace DyadicRank.StoredBit.Pins
open Radix.Joint

abbrev Pairs := (q : ℕ) → ℕ → ZMod q × ZMod q

def scaled (y : Pairs) (i q : ℕ) := (y q i).1 * (y q i).2

/-- Independent scalar reference for one site. -/
def scalar (b k B : ℕ) (y : Pairs) (i : ℕ) (qs : List ℕ) :=
  Radix.accumulate b k B (fun q => (scaled y i q).val) qs

def site (b k m q : ℕ) (c : Seed) (u g x : ℕ) :=
  let y := Bits.times b q u b g
  let d := localDigit b k q c x y.1
  let t := Wide.multiply k m b d.1
  let v := Bits.adc k x t.1 0
  (v.1, y.2 + d.2 + t.2 + v.2)

def siteFee (b k : ℕ) := Bits.productCost b + valueFee b k

theorem scalar_valid {b k B : ℕ} {qs : List ℕ} (y : Pairs) (i : ℕ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, q.Prime ∧ q ≤ 2 ^ b)
    (hB : B < 2 ^ k) (hk : qs.prod < 2 ^ k) :
    Radix.Valid b k B (scaled y i) qs (scalar b k B y i qs) :=
  Radix.accumulate_spec _ _ _ _ _ _ co
    (fun q h => ⟨(hp q h).1, (hp q h).2, rfl⟩) hB hk

/-- Restoring the shared charge recovers the scalar step exactly. -/
theorem site_step {b q : ℕ} [NeZero q] (k B : ℕ) (hq : q ≤ 2 ^ b)
    (a : Radix.State) (u g : ZMod q) :
    let c := seed b k B a.modulus q
    let m := Wide.multiply k a.modulus (b + 1) q
    let p := site b k a.modulus q c u.val g.val a.value
    let r := Radix.step b k B q (u * g).val a
    p.1 = r.value ∧
      a.columns + p.2 + (c.columns + m.2) = r.columns + Bits.productCost b := by
  simp only [site, Bits.times_spec b hq, Radix.step, digit_split, Bits.productCost]
  exact ⟨trivial, by omega⟩

theorem site_spec {b k B q : ℕ} {qs : List ℕ} [NeZero q] (y : Pairs) (i : ℕ)
    (hq : q ≤ 2 ^ b)
    (h₀ : Radix.Valid b k B (scaled y i) qs (scalar b k B y i qs))
    (h₁ : Radix.Valid b k B (scaled y i) (q :: qs) (scalar b k B y i (q :: qs)))
    (hc : (seed b k B qs.prod q).columns +
      (Wide.multiply k qs.prod (b + 1) q).2 = commonFee b k) :
    site b k qs.prod q (seed b k B qs.prod q) (y q i).1.val (y q i).2.val
        (scalar b k B y i qs).value =
      ((scalar b k B y i (q :: qs)).value, siteFee b k) := by
  obtain ⟨hv, ht⟩ := site_step k B hq (scalar b k B y i qs) (y q i).1 (y q i).2
  have he : Radix.step b k B q ((y q i).1 * (y q i).2).val (scalar b k B y i qs) =
      scalar b k B y i (q :: qs) := by simp only [scalar, Radix.accumulate, scaled]
  rw [he, h₀.prod] at hv ht
  rw [h₀.cost, h₁.cost, hc, List.length_cons, Nat.succ_mul] at ht
  refine Prod.ext hv ?_
  change _ = siteFee b k
  unfold siteFee
  have hf := split_fee b k
  omega

end DyadicRank.StoredBit.Pins
