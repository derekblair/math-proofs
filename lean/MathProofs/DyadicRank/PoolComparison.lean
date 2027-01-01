import MathProofs.DyadicRank.PoolRecovery
import MathProofs.DyadicRank.ReservationComparison

/-! Compare the one-time pool overhead against provisioning
fresh arrays. Neither side pays for the other side's provider. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Reservation (request pay provision provision_eq)
open Packed (imageCount)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ} {a : Store n}

theorem vs_fresh (ha : Valid a) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (hr : Room a (request N p)) :
    let r := reservedProfile σ N M w old
    ∃ y b, solve a σ N M w old = (some y,b) ∧ Restored a b ∧ y.1 = r.1 ∧
      (y.2 < r.2 ↔ overhead n < provision n (eligible N p).card (imageCount N p)) := by
  obtain ⟨y,b,hy,hb,hc⟩ := solve_eq ha σ N M w old hr
  have hf := reservedProfile_balance σ N M w old
  have ht := congrArg Prod.snd hc
  have hu := congrArg Prod.snd hf
  simp only [pay,reservedFee] at ht hu
  dsimp only
  refine ⟨y,b,hy,hb,(congrArg Prod.fst hc).trans (congrArg Prod.fst hf).symm,?_⟩
  omega

theorem three_jobs {e : ℕ} (n u : ℕ) (h : 3 ≤ e) :
    overhead n < provision n e u := by
  have hb := Nat.mul_le_mul_right (7*cursorWidth n+1) h
  rw [overhead,provision_eq]
  omega

theorem empty_price (ha : Valid a) (σ : PrimeTable.Screening) (N : Input n) (M : ℕ)
    (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) (he : (eligible N p).card = 0) :
    ∃ b, solve a σ N M w old =
      (some (pay (37*cursorWidth n+5) (scratchProfile σ N M w old)),b) ∧ Restored a b := by
  have hu := Forward.empty_images he
  have hr : Room a (request N p) :=
    (room_iff a N p).mpr (by rw [he,hu,Nat.add_zero,Nat.add_zero]; exact ⟨ha.left,ha.right⟩)
  obtain ⟨y,b,hy,hb,hc⟩ := solve_eq ha σ N M w old hr
  have hz : Reservation.credit N p = 0 := by rw [Reservation.credit,hu,zero_mul]
  have hf : Reservation.surcharge N p + overhead n = 37*cursorWidth n+5 := by
    simp only [Reservation.surcharge,he,Reservation.extra_zero,overhead]
    ring
  rw [hz,hf] at hc
  have hpay : y = pay (37*cursorWidth n+5) (scratchProfile σ N M w old) := hc
  exact ⟨b,by rw [hy,hpay],hb⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
