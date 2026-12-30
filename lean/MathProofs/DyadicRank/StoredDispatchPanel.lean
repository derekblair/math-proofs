import MathProofs.DyadicRank.StoredDispatchFrame

/-! Supply one direction from packets. The returned price includes
the directory paths for opening rows, replay and reading selected rows.
Only the selected count is used to compute the probe allowance. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open StoredBank (build keys terms)
open StoredPivot (cutFee strip)
open StoredStream (clean width readRate)
open Route (Input Panel panel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Window)
variable {n b r q U : ℕ} [Fact q.Prime] {x : Work} {N : Input n} {f : Source n}

def pull (b q r : ℕ) (f : Source n) (P : Panel n)
    (s : Finset (Fin n)) (w : ℕ) (x : Work) :=
  let z := build b q 0 0 r (opens (f s (keys P s))) (StoredBank.entries P s) x.main x.pointers
  (terms q s (StoredBank.entries P s) z.names z.coeff,Work.mk z.mem z.buf,
    z.fee + probes s.card w z.names.card * readRate n)

def pullRate (n b r U : ℕ) :=
  U + (width n+1) + StoredBank.rate (addr b r) b + readRate n

set_option maxHeartbeats 2000000 in
theorem pull_spec (hq : q ≤ 2^b) (hf : Covers N q U f) (hr : 1 ≤ r)
    (xs ys : List (Fin n)) (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (hx : Ready n b r x) :
    let s := xs.toFinset
    let t := ys.toFinset
    let z := pull b q r f (panel (clean N) xs ys).1 s t.card x
    z.1 = strip (ZMod q) N s t ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ cutFee q N s t * pullRate n b r U := by
  obtain ⟨hl,hv⟩ := StoredBank.panel_eq N xs ys
  have hp := (StoredPivot.modular_rank (q := q) N xs.toFinset ys.toFinset).trans hk
  have hm : 0+2*r*(2*r*b) ≤ x.main.size := by
    rw [Nat.zero_add]
    exact (le_max_left _ _).trans hx.main
  have hs : 0+2*r*addr b r ≤ x.pointers.size := by rw [Nat.zero_add]; exact hx.pointers
  obtain ⟨he,_,hc,_,hw,hu,ht⟩ := StoredBank.build_spec hq (opens_spec (hf _ _)) hr hp hm hs
  rw [Nat.zero_add] at hw hu
  dsimp only [pull]
  rw [hl,hv]
  refine ⟨?_,⟨hw.widen le_rfl (le_max_left _ _),hu⟩,?_⟩
  · rw [hc,he]
    exact StoredBank.terms_eq N _ _
  · rw [pullRate,Nat.mul_add]
    refine Nat.add_le_add (ht.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) ?_
    rw [he]
    exact Nat.mul_le_mul_right _ (probes_le N _ _)

end DyadicRank.StoredDispatch
