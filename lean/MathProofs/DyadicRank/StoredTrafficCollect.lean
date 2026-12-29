import MathProofs.DyadicRank.StoredTrafficExit

/-! Replace the flat value port allowance, retaining the shift
register, modulus and shared-bus terms. A rebate on the left keeps
the identity exact in natural arithmetic, including empty inputs. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word)
open Batch (bits)
open Radix.Joint (Feed Good sweep start update busWidth delivery transport ports limit)
open StoredJet (Site)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {W : Type} {n p k l b B H C t : ℕ} {a : Bank}
  {qs : List ℕ} {ok : W → Prop} {f : Feed (Site n p) W} {w : W} {z : Site n p → ℤ}

def common (b k t s : ℕ) := transport b k t 0 + t*(busWidth b k * (s-1))

def rebate (n p k t : ℕ) := (2+p)*n*k*(2+2*t)

theorem replace (b k t n p : ℕ) :
    common b k t ((2+p)*n) + rebate n p k t = delivery b k t ((2+p)*n) := by
  unfold common rebate delivery transport ports
  ring

def collect (k B l : ℕ) (a : Bank) (f : Feed (Site n p) W) (w : W) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) :=
  let u := sweep (step l b k B f) (beginState l n p k w a) h hb ht old
  let v := finish n p l (bits B) B u
  (v.1,v.2+common b k t ((2+p)*n))

set_option maxHeartbeats 1400000 in
theorem collect_spec (ha : l+(2+p)*n*k ≤ a.size) (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hc : qs.Pairwise Nat.Coprime) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t)
    (hf : ∀ q ∈ qs, ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩)
    (old : Word (b*t)) :
    let s := (2+p)*n
    let y := collect k B l a f w h hb ht old
    (∀ i, y.1 i = Cache.bias (bits B) (z i)) ∧
      y.2 + s*(k-(bits B+1)) + rebate n p k t ≤ limit b k t H C s+bits B+premium l n p k t := by
  have hu := sweep_spec (B := B) ha hw hc hk (by omega) h hb ht hf old
  obtain ⟨he,htc⟩ := finish_spec (bits B) B hu
  obtain ⟨hi,hcst⟩ := StoredBias.collect_spec hw hz hc hs hk h hb ht hf old
  refine ⟨fun i => (congrFun he i).trans (hi i),?_⟩
  dsimp only [collect]
  rw [htc]
  simp only [StoredBias.collect,card] at hcst
  refine le_trans (le_of_eq ?_) (Nat.add_le_add_right hcst _)
  rw [← replace]
  ac_rfl

end DyadicRank.StoredTraffic
