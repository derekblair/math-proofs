import MathProofs.DyadicRank.StoredReserveInstall
import MathProofs.DyadicRank.StoredPulseRun

/-! Check the order first and request all eight spans once. Supply
their initial contents to signed delivery through the existing local
bank interface. Subsequent local reads and writes have not been
translated to a single physical address space in this caller. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredArena (lengths blanks bundle)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {k n p r M j l : ℕ} {N : Route.Input n} {d u s : Bank}

def requests (n e p r M : ℕ) :=
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  lengths n e p b r (quota n e r p * coefficient n p b) B

theorem ready (n e p b r L B : ℕ) {xs : List Bank}
    (hs : xs.map Array.size = lengths n e p b r L B) :
    let z := bundle xs 0
    StoredPath.Fits (n+n) (e+2*n) z.space ∧ StoredDispatch.Ready (n+n) b r z.work ∧
      StoredSource.ready n p b L z.source ∧
      0+(2+p)*n*StoredFast.oddWide 2 B ≤ z.scratch.size := by
  have hl := (StoredArena.bundle_spec 0 hs).1
  have hu := (congrArg (List.map Array.size) hl).trans hs
  simp only [StoredArena.Banks.list,lengths,List.map_cons,List.map_nil,
    List.cons.injEq,and_true] at hu
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hu
  exact ⟨⟨h₁.ge,h₂.ge⟩,⟨h₃.ge,h₄.ge⟩,⟨h₅.ge,h₆.ge,h₇.ge⟩,
    (Nat.zero_add _).trans_le h₈.ge⟩

def run (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (k : ℕ) (s : Bank) (l : ℕ) (u : Bank) (prev : OddBank 2 (WordSieve.bound n M p))
    (j : ℕ) (a : Bank) :=
  let t := StoredOrder.seeded n e d ((StoredInput.size_le n e).trans hd)
  match t.1 with
  | none => (false,a,t.2.2)
  | some o =>
    let v := install k (requests n e p r M) s
    match v.1 with
    | none => (false,a,t.2.2+v.2.2)
    | some xs =>
      let z := bundle xs 0
      let y := StoredPulse.deliver o e p r M t.2.1 z.space z.work l u z.source 0 z.scratch prev j a
      (true,y.1,y.2+(t.2.2+v.2.2))

def charge (n e p r M j l A : ℕ) :=
  StoredPulse.core n e (Route.height n) p r M j l 0 +
    (StoredOrder.fee n e+bits n+fee A 8 (StoredArena.room n e p r M))

theorem run_short {o : Order (Fin n)} (hg : StoredInput.Image o N d)
    (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (h : s.size < k+StoredArena.room n (Arena.entries N) p r M)
    (prev : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) :
    let e := Arena.entries N
    run n e p r M d hd k s l u prev j a =
      (false,a,StoredOrder.fee n e+bits n+checkFee (bits s.size) 8) := by
  obtain ⟨he,_,_,hf⟩ := StoredOrder.open_spec hg ((StoredInput.size_le _ _).trans hd)
  have hv := reject (ws := requests n (Arena.entries N) p r M) h
  dsimp only [run]
  rw [StoredOrder.seeded_eq]
  dsimp only
  rw [he]
  dsimp only
  have hl : (requests n (Arena.entries N) p r M).length = 8 := rfl
  simp only [hv,hf,hl]

set_option maxHeartbeats 1800000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredInput.Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : k+StoredArena.room n (Arena.entries N) p r M ≤ s.size)
    (prev : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (hout : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let e := Arena.entries N
    let z := run n e p r M d hd k s l u prev j a
    z.1 = true ∧ reply N M rows j a z.2 ∧
      z.2.2 + paid n p (WordSieve.bound n M p) ≤ charge n e p r M j l (bits s.size) := by
  intro e
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let L := quota n e r p * coefficient n p b
  let z := bundle (blanks (requests n e p r M)) 0
  obtain ⟨he,hg',hd',hf⟩ := StoredOrder.open_spec hg ((StoredInput.size_le _ _).trans hd)
  obtain ⟨hv,_,_,hc⟩ := install_spec (ws := requests n e p r M) hs
  obtain ⟨hspace,hx,hu,hslot⟩ := ready n e p b r L B
    (StoredArena.blanks_sizes (lengths n e p b r L B))
  have h := StoredPulse.deliver_spec o hn rows hm hw hi hr hp ha hg' (hd.trans_eq hd'.symm)
    hspace z.work hx z.source hu 0 z.scratch hslot prev a hout
  rw [Arena.depth_eq] at h
  dsimp only [run]
  rw [StoredOrder.seeded_eq]
  dsimp only
  rw [he]
  dsimp only
  rw [hv]
  have ht := Nat.add_le_add (Nat.add_le_add_right hf.le (bits n)) hc.le
  exact ⟨rfl,StoredDispatch.add_price h ht⟩

end DyadicRank.StoredReserve
