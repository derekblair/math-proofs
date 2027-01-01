import MathProofs.DyadicRank.SlabRun

/-! Count actual bit probes separately from arithmetic, decoding
and graph discovery. A rejected full claim reads just the cursor. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (narrow)
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m} {s : Pages n m}

def editProbes (n m : ℕ) := 2*pageWidth n + 3*cursorWidth m

def meterClaim (m k : ℕ) (a : Bank) (N : Input n) (p : ℕ) :
    (Option (Fin m × ℕ × ℕ) × Bank) × ℕ :=
  let d := cursorWidth m
  let j := fetch d (topAt n m k) a
  if j.1.val < m then
    let u := fetch d (idsAt n m k+j.1.val*d) a
    match (indexCode m).read u.1 with
    | none => ((none,a),j.2+u.2)
    | some i =>
      let loc := k+i.val*pageWidth n
      let v := fetch (pageWidth n) loc a
      match acquire (decodePage n v.1) 0 N p with
      | (none,_) => ((none,a),j.2+u.2+v.2)
      | (some c,x) =>
        let w := put (pageWidth n) loc (encodePage x) a
        let t := put d (topAt n m k) (narrow d (j.1.val+1)) w.1
        ((some (i,c),t.1),j.2+u.2+v.2+w.2+t.2)
  else ((none,a),j.2)

theorem meterClaim_accept (N : Input n) (p : ℕ) (ha : (claim m k a N p).1 ≠ none) :
    meterClaim m k a N p = (claim m k a N p,editProbes n m) := by
  have hi : (fetch (cursorWidth m) (topAt n m k) a).1.val < m := by
    by_contra hn
    apply ha
    have hstop : nextId m (idsAt n m k) (top n m k a) a = none := by
      unfold nextId
      exact ite_eq_right hn
    simp only [claim,hstop]
  cases hu : (indexCode m).read (fetch (cursorWidth m)
      (idsAt n m k+(fetch (cursorWidth m) (topAt n m k) a).1.val*cursorWidth m) a).1 with
  | none => exact (ha (by simp only [claim,nextId,top,load,ite_eq_left hi,hu])).elim
  | some i =>
    cases hv : acquire (decodePage n (fetch (pageWidth n) (k+i.val*pageWidth n) a).1) 0 N p with
    | mk o x =>
      cases o with
      | none =>
        exact (ha (by simp only [claim,nextId,top,page,load,ite_eq_left hi,hu,hv])).elim
      | some c =>
        simp only [meterClaim,claim,nextId,top,page,load,ite_eq_left hi,hu,hv,fetch_probes,put_probes]
        apply Prod.ext
        · rfl
        · change cursorWidth m + cursorWidth m + pageWidth n + pageWidth n +
            cursorWidth m = editProbes n m
          unfold editProbes
          omega

theorem Mirror.meterClaim (h : Mirror k orig a r) (hr : Backed r s) (N : Input n) (p : ℕ) :
    Slab.meterClaim m k a N p =
      (Slab.claim m k a N p,if top n m k a = m then cursorWidth m else editProbes n m) := by
  by_cases he : top n m k a = m
  · have hj : (fetch (cursorWidth m) (topAt n m k) a).1.val = m := he
    have hf := (h.full hr N p).mpr (hr.occupancy.trans (h.top_eq.symm.trans he))
    rw [hf,ite_eq_left he]
    simp [Slab.meterClaim,hj,fetch_probes]
  · rw [ite_eq_right he]
    apply meterClaim_accept
    intro hh
    exact he (h.top_eq.trans ((hr.refusal N p).mp ((h.claim N p).1.symm.trans hh)))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
