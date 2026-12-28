import MathProofs.DyadicRank.SlabClaimFee
import MathProofs.DyadicRank.PageReply

/-! Release checks the record before touching the stack. Charge a
separate page read for the suspended consumer, with no sharing. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow)
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {a : Bank}

def meterDrop (n k : ℕ) (a : Bank) (i : Fin m) : (Bool × Bank) × ℕ :=
  let d := cursorWidth m
  let loc := k+i.val*pageWidth n
  let v := fetch (pageWidth n) loc a
  match release (decodePage n v.1) 0 with
  | (false,_) => ((false,a),v.2)
  | (true,x) =>
    let u := fetch d (topAt n m k) a
    let j := u.1.val-1
    let b := put (pageWidth n) loc (encodePage x) a
    let c := put d (idsAt n m k+j*d) ((indexCode m).write i) b.1
    let t := put d (topAt n m k) (narrow d j) c.1
    ((true,t.1),v.2+u.2+b.2+c.2+t.2)

theorem meterDrop_eq (n k : ℕ) (a : Bank) (i : Fin m) :
    meterDrop n k a i =
      (drop n k a i,if (drop n k a i).1 then editProbes n m else pageWidth n) := by
  cases he : release (decodePage n (fetch (pageWidth n) (k+i.val*pageWidth n) a).1) 0 with
  | mk ok x =>
    cases ok with
    | false => simp only [meterDrop,drop,page,load,he,fetch_probes,Bool.false_eq_true,ite_false]
    | true =>
      simp only [meterDrop,drop,page,load,he,fetch_probes,put_probes,ite_true]
      apply Prod.ext
      · rfl
      · change pageWidth n + cursorWidth m + pageWidth n + cursorWidth m +
          cursorWidth m = editProbes n m
        unfold editProbes
        omega

theorem call_probes (N : Input n) (p : ℕ) (i : Fin m) (b : Bank)
    (ha : (claim m k a N p).1 ≠ none) (hb : (drop n k b i).1 = true) :
    (meterClaim m k a N p).2 + (fetch (pageWidth n) (k+i.val*pageWidth n) b).2 +
      (meterDrop n k b i).2 = 5*pageBits n + 6*cursorWidth m := by
  rw [meterClaim_accept N p ha,fetch_probes,meterDrop_eq,hb,if_pos rfl]
  change editProbes n m + pageWidth n + editProbes n m = _
  rw [editProbes,pageWidth_eq]
  omega

theorem probe_allowance (n m : ℕ) :
    5*pageBits n + 6*cursorWidth m + (6*cursorWidth m+11) = pageTraffic n m := by
  rw [pageTraffic_eq]
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
