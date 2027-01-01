import MathProofs.DyadicRank.StoredArenaReady
import MathProofs.DyadicRank.StoredOrderSeed
import MathProofs.DyadicRank.StoredInputReject

/-! Delay workspace setup until the order is accepted. The input
bank is passed only once, and the recovery bank starts at zero.
The caller can supply different implementations of the eight banks. -/
noncomputable section
namespace DyadicRank.StoredArena
open Batch (bits)
open MomentLocal (quota)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l T : ℕ} {N : Route.Input n} {d u : Bank}

def execute (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (l : ℕ) (u : Bank) (setup : Unit → Banks) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank) :=
  let t := StoredOrder.seeded n e d ((StoredInput.size_le n e).trans hd)
  match t.1 with
  | none => (false,a,t.2.2)
  | some o =>
    let z := setup ()
    let y := StoredMeter.deliver o e p r M t.2.1 z.space z.work l u z.source 0 z.scratch prev j a
    (true,y.1,y.2+t.2.2+z.cost)

theorem execute_eq (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (l : ℕ) (u : Bank) (setup : Unit → Banks) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank) :
    let z := setup ()
    let y := StoredInput.run n e p r M d hd z.space z.work l u z.source 0 z.scratch prev j a
    execute n e p r M d hd l u setup prev j a =
      (y.1,y.2.1,y.2.2+bits n+(if y.1 then z.cost else 0)) := by
  dsimp only [execute,StoredInput.run]
  rw [StoredOrder.seeded_eq]
  cases (StoredOrder.parse n e d ((StoredInput.size_le n e).trans hd)).1 <;>
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,ite_true,Nat.add_assoc]

theorem reject (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (l : ℕ) (u : Bank) (setup : Unit → Banks) (prev : OddBank 2 (bound n M p))
    (j : ℕ) (a : Bank)
    (bad : ¬ ((StoredInput.read n e d).1.length = n ∧ (StoredInput.read n e d).1.Nodup)) :
    let z := execute n e p r M d hd l u setup prev j a
    z.1 = false ∧ z.2.1 = a ∧ z.2.2 ≤ StoredOrder.fee n e + bits n := by
  let t := setup ()
  obtain ⟨hf,ha,hc⟩ := StoredInput.rejected n e p r M d hd t.space t.work l u t.source
    0 t.scratch prev j a bad
  rw [execute_eq]
  simp only [t] at hf ha hc
  simp only [hf,ha,Bool.false_eq_true,ite_false,Nat.add_zero,true_and]
  exact Nat.add_le_add_right hc _

def charge (n e p r M j l T : ℕ) := StoredInput.charge n e p r M j l 0 + bits n + T

set_option maxHeartbeats 2200000 in
theorem execute_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredInput.Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (setup : Unit → Banks) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    let z := setup ()
    (StoredPath.Fits (n+n) (e+2*n) z.space ∧ StoredDispatch.Ready (n+n) b r z.work ∧
      StoredSource.ready n p b L z.source ∧
      0+(2+p)*n*oddWide 2 B ≤ z.scratch.size ∧ z.cost = T) →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let y := execute n e p r M d hd l u setup prev j a
      y.1 = true ∧ reply N M rows j a y.2 ∧ y.2.2 + paid n p B ≤ charge n e p r M j l T := by
  intro e B b L z h prev a hout
  obtain ⟨hs,hx,hv,hslot,hc⟩ := h
  obtain ⟨ht,hy⟩ := StoredInput.run_spec o hn rows hm hw hi hr hp ha hg hd hs
    z.work hx z.source hv 0 z.scratch hslot prev a hout
  rw [execute_eq]
  dsimp only [z] at ht
  rw [ht,ite_eq_left rfl]
  exact ⟨rfl,StoredDispatch.add_price (StoredDispatch.add_price hy (le_refl (bits n))) hc.le⟩

end DyadicRank.StoredArena
