import MathProofs.DyadicRank.StoredBiasRun
import MathProofs.DyadicRank.StoredBiasStore

/-! The sweep, short biased decoder, explicit site order and bounded
output writes work with any feed satisfying the joint contract. -/
noncomputable section
namespace DyadicRank.StoredBias
open Radix.Joint (Feed Good limit)
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredJet (Site)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {W : Type} {n p b k B t H C j : ℕ} {qs : List ℕ}
  {f : Feed (Site n p) W} {w : W} {ok : W → Prop} {z : Site n p → ℤ} {a : Bank}

def deliver (k B : ℕ) (f : Feed (Site n p) W) (w : W) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) (j : ℕ) (a : Bank) :=
  let y := collect k B f w h hb ht old
  let u := store j (bits B) y.1 a
  (u.1,y.2+u.2)

theorem deliver_spec (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hc : qs.Pairwise Nat.Coprime) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t)
    (hf : ∀ q ∈ qs, ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩)
    (old : Word (b*t)) (ha : j+(2+p)*n*(bits B+1) ≤ a.size) :
    let s := (2+p)*n
    let u := deliver k B f w h hb ht old j a
    Window j (j+s*(bits B+1)) a u.1 ∧
      (∀ i : Site n p, answer j (bits B) u.1 i = z i) ∧
      u.2 + s*(k-(bits B+1)) ≤
        limit b k t H C s + bits B + s*price j n p (bits B) := by
  let y := collect k B f w h hb ht old
  have hcard : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  obtain ⟨he,hl⟩ := collect_spec hw hz hc hs hk h hb ht hf old
  rw [hcard] at hl
  obtain ⟨hu,hi,htc⟩ := store_spec y.1 ha
  refine ⟨hu,fun i => (hi i).trans ?_,?_⟩
  · exact (congrArg (Cache.readInt (b := bits B)) (he i)).trans
      (Cache.bias_ok _ _ ((hz i).trans_lt (Int.ofNat_lt.mpr (lt_two_pow B))))
  · change y.2 + (store j (bits B) y.1 a).2 + _ ≤ _
    rw [Nat.add_right_comm,htc]
    exact Nat.add_le_add_right hl _

end DyadicRank.StoredBias
