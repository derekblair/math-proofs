import MathProofs.DyadicRank.StoredOrderOpen
import MathProofs.DyadicRank.StoredMeterDelivery

/-! One bank carries the graph and the order on entry. After checking
the permutation and reading the lists, reuse that bank for insertion
frames and then packets. A failed check leaves the output untouched. -/
noncomputable section
namespace DyadicRank.StoredInput
open Batch (bits)
open MomentLocal (quota)
open StoredDispatch (Work Ready add_price)
open StoredFast (oddBits oddWide OddBank)
open StoredNet (coefficient)
open StoredPhysical (paid)
open StoredCover (reply)
open StoredIndex (Space)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r M j l : ℕ} {N : Route.Input n} {d u : Bank} {s : Space}

def run (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (s : Space) (x : Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let t := StoredOrder.parse n e d ((size_le n e).trans hd)
  match t.1 with
  | none => (false,a,t.2.2)
  | some o =>
    let z := StoredMeter.deliver o e p r M t.2.1 s x l u v i scratch prev j a
    (true,z.1,z.2+t.2.2)

def charge (n e p r M j l i : ℕ) :=
  StoredMeter.charge n e (Route.height n) p r M j l i + StoredOrder.fee n e

set_option maxHeartbeats 2400000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image l M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : Image o N d) (hd : StoredThread.space n (Arena.entries N) ≤ d.size)
    (hs : StoredPath.Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let B := bound n M p
    let b := oddBits 2 B
    let L := quota n e r p * coefficient n p b
    ∀ (x : Work), Ready (n+n) b r x →
    ∀ (v : Bank × Bank × Bank), StoredSource.ready n p b L v →
    ∀ (i : ℕ) (scratch : Bank), i+(2+p)*n*oddWide 2 B ≤ scratch.size →
    ∀ (prev : OddBank 2 B) (a : Bank), j+(2+p)*n*(bits B+1) ≤ a.size →
      let z := run n e p r M d hd s x l u v i scratch prev j a
      z.1 = true ∧ reply N M rows j a z.2 ∧
        z.2.2 + paid n p B ≤ charge n e p r M j l i := by
  intro e B b L x hx v hv i scratch hslot prev a hout
  obtain ⟨he,hg',hd',hf⟩ := StoredOrder.open_spec hg ((size_le _ _).trans hd)
  have h := StoredMeter.deliver_spec o hn rows hm hw hi hr hp ha hg' (hd.trans_eq hd'.symm)
    hs x hx v hv i scratch hslot prev a hout
  rw [Arena.depth_eq] at h
  dsimp only [run]
  rw [he]
  exact ⟨rfl,add_price h hf.le⟩

end DyadicRank.StoredInput
