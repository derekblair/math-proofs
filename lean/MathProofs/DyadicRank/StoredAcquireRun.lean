import MathProofs.DyadicRank.StoredAcquireGraph
import MathProofs.DyadicRank.StoredAcquireWeights

/-! The input to the signed caller is one unpadded external bank.
Only dimensions, widths and the separate storage and prime state
are supplied. The graph, order, occurrence count and signed rows
are not run arguments. Sizes are charged as supplied tagged words. -/
noncomputable section
namespace DyadicRank.StoredAcquire
open Batch (bits lt_two_pow)
open StoredCover (reply)
open StoredDispatch (add_price)
open StoredFast (OddBank)
open StoredLinked (width footprint write write_spec extra)
open StoredPhysical (paid)
open StoredReserve (checkEnd checkEnd_eq)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {B n p r M j : ℕ} {N : Route.Input n} {u m d : Bank}

/-- Before clearing the directory, compare the supplied tagged end
with capacity. Repeat on the actual packet bank before signed use. -/
def fits (cap need : ℕ) := checkEnd cap (addr (bits cap) need)

theorem fits_eq (cap need : ℕ) : fits cap need = (decide (need ≤ cap),bits cap+2) :=
  checkEnd_eq (lt_two_pow cap) need

theorem fits_sound {cap need : ℕ} (h : (fits cap need).1 = true) : need ≤ cap := by
  rw [fits_eq] at h
  exact of_decide_eq_true h

def dispatch (B n e p r M : ℕ) (u m d : Bank) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank) :=
  let A := width n e
  let c := fits m.size (footprint A n e)
  let b := fits d.size (StoredThread.space n e)
  let k := c.2+b.2+2
  if c.1 && b.1 then
    let t := acquire B n e u m
    if t.1 then
      let y := write A n e t.2.1 d
      let g := fits y.1.size (StoredThread.space n e)
      let v := k+t.2.2+y.2+g.2+2
      if h : g.1 = true then
        let z := StoredEdge.recycle n e p r M y.1 (fits_sound h) t.2.1 0 u prev j a
        (z.1,z.2.1,z.2.2+v)
      else (false,a,v)
    else (false,a,k+t.2.2+1)
  else (false,a,k)

def cost (B n e cap packet : ℕ) :=
  (bits cap+2)+(bits packet+2)+2+price B n e+
    (StoredInput.stamp n e+extra (width n e) n e)+(bits packet+2)+2

set_option maxHeartbeats 2800000 in
theorem dispatch_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image 0 M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Graph p M o N u) (hb : u.size < 2^B)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredEdge.space n (Arena.entries N) p r M ≤ m.size)
    (prev : OddBank 2 (bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := dispatch B n e p r M u m d prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (bound n M p) ≤
        StoredEdge.allowance n e p r M j 0 (bits m.size)+cost B n e m.size d.size := by
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  obtain ⟨hx,he,ht,hc⟩ := acquire_spec hg hb hs₁
  obtain ⟨hv,hy,hf⟩ := write_spec ht ((StoredInput.size_le _ _).trans hd)
  have hd' := hd.trans_eq hv.size.symm
  have hm' := (Nat.zero_add _).trans_le (hs₂.trans_eq he.size.symm)
  obtain ⟨hz,hu⟩ := StoredEdge.recycle_spec o hn rows hm hw hi hr hp ha hy hd' hm' prev a hout
  rw [he.size] at hu
  have guard {cap need : ℕ} (h : need ≤ cap) : (fits cap need).1 = true := by
    rw [fits_eq]
    exact decide_eq_true h
  have fee (cap need : ℕ) : (fits cap need).2 = bits cap+2 := congrArg Prod.snd (fits_eq _ _)
  dsimp only [dispatch]
  simp only [guard hs₁,guard hd,Bool.and_self,ite_true,hx]
  rw [dite_eq_left (guard hd')]
  simp only [fee,hv.size,hc,hf]
  exact ⟨hz,add_price hu le_rfl⟩

def run (B n p r M : ℕ) (u m d : Bank) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank) :=
  let f := frame B n p M u.size
  match f.1 with
  | none => (false,a,f.2+1)
  | some (e,s,v) =>
    let h := validate B M u s v true 0
    if h.1 then
      let z := dispatch B n e p r M u m d prev j a
      (z.1,z.2.1,z.2.2+(f.2+h.2+2))
    else (false,a,f.2+h.2+2)

def charge (B n e p r M j cap packet : ℕ) :=
  StoredEdge.allowance n e p r M j 0 (bits cap)+cost B n e cap packet+
    (frameFee B+(sites n p*validFee B M+1)+2)

set_option maxHeartbeats 2800000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image 0 M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Graph p M o N u) (hb : Fits B n p M u.size)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredEdge.space n (Arena.entries N) p r M ≤ m.size)
    (prev : OddBank 2 (bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let z := run B n p r M u m d prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (bound n M p) ≤ charge B n (Arena.entries N) p r M j m.size d.size := by
  obtain ⟨hz,hc⟩ := dispatch_spec o hn rows hm hw hi hr hp ha hg hb.stop hd hs prev a hout
  have hv := weights_ok hb.base rows hi hw
  have hf : frame B n p M u.size = (some (Arena.entries N,sites n p,front n p M),frameFee B) := by
    rw [hg.length] at hb ⊢
    exact frame_ok hb
  simp only [run,hf,hv,ite_true]
  exact ⟨hz,add_price hc le_rfl⟩

end DyadicRank.StoredAcquire
