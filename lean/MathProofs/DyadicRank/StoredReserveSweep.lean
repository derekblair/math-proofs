import MathProofs.DyadicRank.StoredReservePlan
import MathProofs.DyadicRank.StoredArenaZeroFill

/-! Clear one contiguous interval in place. The counter is obtained
by subtracting the saved base from the exclusive end. Neither the
cursor nor the countdown needs an unbounded sum of the requests. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Arena (Word narrow narrow_ok)
open StoredArena (Block zeroFee)
open StoredOrder (counter off remaining retreat_eq smaller)
open Radix.PrimeTape (retreat)
open MomentPacked.Cursor (index index_eq step step_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A k n : ℕ} {d : Bank}

def sweepLoop (c : Option (Word A)) (s : Block A) : Block A :=
  match c with
  | none => {s with cost := s.cost+1}
  | some x =>
    let t := step s.pos
    let r := retreat x
    let b := s.bank.setIfInBounds (index s.pos) off
    sweepLoop r.1 ⟨b,t.1,s.cost+((A+2)+t.2+r.2+1)⟩
termination_by remaining c
decreasing_by exact smaller x

theorem sweepLoop_spec (p : ℕ) (hd : k+n ≤ d.size) (ha : k+n < 2^A) :
    let z := sweepLoop (counter A n) ⟨d,addr A k,p⟩
    Window k (k+n) d z.bank ∧
      (∀ i, k ≤ i → i < k+n → z.bank[i]? = some off) ∧
      z.pos = addr A (k+n) ∧ z.cost = p+n*zeroFee A+1 := by
  induction n generalizing k d p with
  | zero =>
    rw [counter,sweepLoop]
    exact ⟨Window.refl _ _ _,fun _ h g => (not_lt.mpr h g).elim,rfl,by simp⟩
  | succ n ih =>
    have hk : k < d.size := by omega
    have hx : k < 2^A := by omega
    have hn : n < 2^A := by omega
    let b := d.setIfInBounds k off
    have hb : b.size = d.size := by simp [b]
    have hw : Window k (k+1) d b := by
      refine ⟨hb,?_⟩
      intro j hj
      have hne : k ≠ j := by omega
      exact Array.getElem?_setIfInBounds_ne hne
    obtain ⟨he,hz,ht,hc⟩ := ih (d := b) (k := k+1) (p+zeroFee A)
      (by rw [hb]; omega) (by omega)
    rw [counter,sweepLoop]
    simp only [retreat_eq,narrow_ok _ _ hn,index_eq hx,step_eq]
    have hstop : k+(n+1) = k+1+n := by omega
    rw [hstop]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (he.widen (Nat.le_succ _) le_rfl),?_,ht,hc.trans ?_⟩
    · intro j hj hg
      rcases Nat.eq_or_lt_of_le hj with rfl|hlt
      · exact (he.same _ (Or.inl (Nat.lt_succ_self _))).trans (Array.getElem?_setIfInBounds_self_of_lt hk)
      · exact hz j hlt hg
    · rw [Nat.succ_mul]
      omega

def sweep (base stop : Option (Word A)) (d : Bank) : Block A :=
  let h := Bits.adc A (index stop) (2^A-1-index base) 1
  let r := retreat (narrow A h.1)
  sweepLoop r.1 ⟨d,base,h.2+r.2⟩

def sweepFee (A n : ℕ) := A+A+n*zeroFee A+1

theorem sweep_spec (hd : k+n ≤ d.size) (ha : k+n < 2^A) :
    let z := sweep (addr A k) (addr A (k+n)) d
    Window k (k+n) d z.bank ∧
      (∀ i, k ≤ i → i < k+n → z.bank[i]? = some off) ∧
      z.pos = addr A (k+n) ∧ z.cost = sweepFee A n := by
  have hk : k < 2^A := by omega
  have hn : n < 2^A := by omega
  have hi : k+n+(2^A-1-k)+1 = n+2^A := by omega
  have hu : narrow A (n+2^A) = narrow A n := Fin.ext (Nat.add_mod_right _ _)
  simp only [sweep,index_eq hk,index_eq ha,
    Bits.adc_spec A (k+n) (2^A-1-k) 1 ha (by omega) (by decide),
    hi,hu,retreat_eq,narrow_ok _ _ hn]
  exact sweepLoop_spec (A+A) hd ha

end DyadicRank.StoredReserve
