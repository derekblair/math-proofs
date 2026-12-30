import MathProofs.DyadicRank.StoredEdgeBudget

/-! After validating the packed permutation, reuse the entire former
edge bank, starting at zero. The signed feed now invokes the choice
machine with the field and replay allowances. -/
noncomputable section
namespace DyadicRank.StoredEdge
open StoredReserve (requests ready install reject install_spec checkFee fee)
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredArena (lengths blanks bundle)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {d u s : Bank}

def recycle (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (s : Bank) (l : ℕ) (u : Bank) (prev : OddBank 2 (WordSieve.bound n M p))
    (j : ℕ) (a : Bank) :=
  let t := StoredOrder.seeded n e d ((StoredInput.size_le n e).trans hd)
  match t.1 with
  | none => (false,a,t.2.2)
  | some o =>
    let v := install 0 (requests n e p r M) s
    match v.1 with
    | none => (false,a,t.2.2+v.2.2)
    | some xs =>
      let z := bundle xs 0
      let y := StoredChoice.deliver (schedule n e p r M) o e p r M t.2.1 z.space z.work l u z.source 0 z.scratch prev j a
      (true,y.1,y.2+(t.2.2+v.2.2))

def allowance (n e p r M j l A : ℕ) :=
  StoredChoice.core (schedule n e p r M) n e (Route.height n) p r M j l 0 +
    (StoredOrder.fee n e+bits n+fee A 8 (StoredArena.room n e p r M))

theorem recycle_short {o : Order (Fin n)} (hg : StoredInput.Image o N d)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (h : s.size < 0+StoredArena.room n (Arena.entries N) p r M)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :
    let e := Arena.entries N
    recycle n e p r M d hd s l u prev j a =
      (false,a,StoredOrder.fee n e+bits n+checkFee (bits s.size) 8) := by
  obtain ⟨he,_,_,hf⟩ := StoredOrder.open_spec hg ((StoredInput.size_le _ _).trans hd)
  have hv := reject (ws := requests n (Arena.entries N) p r M) h
  dsimp only [recycle]
  rw [StoredOrder.seeded_eq]
  dsimp only
  rw [he]
  dsimp only
  have hl : (requests n (Arena.entries N) p r M).length = 8 := rfl
  simp only [hv,hf,hl]

set_option maxHeartbeats 2600000 in
theorem recycle_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredInput.Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : 0+StoredArena.room n (Arena.entries N) p r M ≤ s.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := recycle n e p r M d hd s l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ allowance n e p r M j l (bits s.size) := by
  intro e
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  let z := bundle (blanks (requests n e p r M)) 0
  obtain ⟨he,hg',hd',hf⟩ := StoredOrder.open_spec hg ((StoredInput.size_le _ _).trans hd)
  obtain ⟨hv,_,_,hc⟩ := install_spec (ws := requests n e p r M) hs
  obtain ⟨hspace,hx,hu,hslot⟩ := ready n e p b r L B
    (StoredArena.blanks_sizes (lengths n e p b r L B))
  have h := StoredChoice.deliver_spec (schedule n e p r M) o hn rows hm hw hi hr hp ha hg' (hd.trans_eq hd'.symm)
    hspace z.work hx z.source hu 0 z.scratch hslot prev a hout
  rw [Arena.depth_eq] at h
  dsimp only [recycle]
  rw [StoredOrder.seeded_eq]
  dsimp only
  rw [he]
  dsimp only
  rw [hv]
  have ht := Nat.add_le_add (Nat.add_le_add_right hf.le (bits n)) hc.le
  exact ⟨rfl,StoredDispatch.add_price h ht⟩

end DyadicRank.StoredEdge
