import MathProofs.DyadicRank.StoredReserveViews

/-! No data access precedes the guard. On a successful request expose
the eight views of the cleared interval. Releasing all the views
allows another request at the same base, even with a new partition. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Batch (bits lt_two_pow)
open StoredArena (blanks)
open StoredOrder (off)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {k : ℕ} {ws : List ℕ} {d : Bank}

def install (k : ℕ) (ws : List ℕ) (d : Bank) : Option (List Bank) × Bank × ℕ :=
  let c := addr (bits d.size) k
  let z := plan (bits d.size) ws c
  let g := checkEnd d.size z.stop
  if g.1 then
    let t := sweep c z.stop d
    (some (views t.bank z.spans),t.bank,z.fee+g.2+t.cost)
  else (none,d,z.fee+g.2)

def fee (A m H : ℕ) := checkFee A m + sweepFee A H

theorem reject (h : d.size < k+ws.sum) :
    install k ws d = (none,d,checkFee (bits d.size) ws.length) := by
  obtain ⟨hg,hc⟩ := check_spec (lt_two_pow d.size) ws k
  simp only [install,hg,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc]

theorem install_spec (hd : k+ws.sum ≤ d.size) :
    let z := install k ws d
    z.1 = some (blanks ws) ∧ Window k (k+ws.sum) d z.2.1 ∧
      (∀ i, k ≤ i → i < k+ws.sum → z.2.1[i]? = some off) ∧
      z.2.2 = fee (bits d.size) ws.length ws.sum := by
  have ha := hd.trans_lt (lt_two_pow d.size)
  obtain ⟨hg,hc⟩ := check_spec (lt_two_pow d.size) ws k
  obtain ⟨hw,hz,_,hf⟩ := sweep_spec hd ha
  have he := zero_chunks (hd.trans_eq hw.size.symm) hz
  have hp := (plan_eq (bits d.size) k ws).1
  simp only [install,hg,decide_eq_true_eq,ite_eq_left hd,hc]
  rw [hp,views_eq _ ha,he,hf]
  exact ⟨rfl,hw,hz,rfl⟩

theorem reuse {vs : List ℕ} (hd : k+max ws.sum vs.sum ≤ d.size) :
    let t := install k ws d
    let z := install k vs t.2.1
    t.1 = some (blanks ws) ∧ z.1 = some (blanks vs) ∧
      Window k (k+max ws.sum vs.sum) d z.2.1 ∧
      t.2.2+z.2.2 = fee (bits d.size) ws.length ws.sum + fee (bits d.size) vs.length vs.sum := by
  obtain ⟨ht,hw,_,hc⟩ := install_spec (by omega : k+ws.sum ≤ d.size)
  obtain ⟨hz,hu,_,hf⟩ := install_spec ((by omega : k+vs.sum ≤ d.size).trans_eq hw.size.symm)
  rw [hw.size] at hf
  exact ⟨ht,hz,(hw.widen le_rfl (by omega)).trans (hu.widen le_rfl (by omega)),
    congrArg₂ Nat.add hc hf⟩

end DyadicRank.StoredReserve
