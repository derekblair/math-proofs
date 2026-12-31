import MathProofs.DyadicRank.StoredCapacityPlan

/-! Start from one immutable bank and dimensions. One frame
determines the raw count. After validating the weights, allocate
a slab, a reusable packet and a fresh answer array, in that order.
The prime product workspace can start with the zero word. -/
noncomputable section
namespace DyadicRank.StoredCapacity
open Batch (bits lt_two_pow)
open StoredAcquire (sites front frame frameFee validate validFee dispatch)
open StoredArena (zeroFill zeroFee zeroFill_eq)
open StoredCover (reply)
open StoredPhysical (paid)
open StoredFast (OddBank oddBits)
open WordSieve (bound)
open Sieve.Pinned (Rows)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M r : ℕ} {N : Route.Input n} {u : Bank}

def fresh (k : ℕ) : Bank × ℕ :=
  let t := zeroFill (bits k) k
  (t.bank,t.cost)

def blank (k : ℕ) : Bank := Array.replicate k StoredOrder.off
def initFee (k : ℕ) := k*zeroFee (bits k)+(bits k+1)

theorem fresh_eq (k : ℕ) : fresh k = (blank k,initFee k) := by
  simp only [fresh,zeroFill_eq (lt_two_pow k),blank,initFee]

def seedBits (B : ℕ) := oddBits 2 B * Radix.requests B

def provision (A n e p r M : ℕ) (u : Bank) :=
  let t := plan n e p r M
  let m := fresh t.slab
  let d := fresh t.packet
  let a := fresh t.output
  let k := seedBits (bound n M p)
  let z := dispatch A n e p r M u m.1 d.1 (Arena.narrow k 0) 0 a.1
  (z.1,z.2.1,z.2.2+(t.columns+m.2+d.2+a.2+k))

def extra (n e p r M : ℕ) :=
  let t := expected n e p r M
  t.columns+initFee t.slab+initFee t.packet+initFee t.output+seedBits (bound n M p)

def charge (A n e p r M : ℕ) :=
  let t := expected n e p r M
  StoredEdge.allowance n e p r M 0 0 (bits t.slab)+StoredAcquire.cost A n e t.slab t.packet+
    extra n e p r M

set_option maxHeartbeats 2800000 in
theorem provision_spec {A : ℕ} (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image 0 M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredAcquire.Graph p M o N u) (hb : u.size < 2^A) :
    let e := Arena.entries N
    let z := provision A n e p r M u
    z.1 = true ∧ reply N M rows 0 (blank ((2+p)*n*(bits (bound n M p)+1))) z.2 ∧
      z.2.2 + paid n p (bound n M p) ≤ charge A n e p r M := by
  let e := Arena.entries N
  let t := expected n e p r M
  have len (k : ℕ) : (blank k).size = k := by simp [blank]
  have hd : StoredThread.space n e ≤ (blank t.packet).size := (len _).ge
  have hs : StoredEdge.space n e p r M ≤ (blank t.slab).size := (len _).ge
  have ho : 0+(2+p)*n*(bits (bound n M p)+1) ≤ (blank t.output).size :=
    (Nat.zero_add _).trans_le (len _).ge
  let old : OddBank 2 (bound n M p) := Arena.narrow (seedBits (bound n M p)) 0
  obtain ⟨hz,hc⟩ := StoredAcquire.dispatch_spec o hn rows hm hw hi hr hp ha hg hb hd hs
    old (blank t.output) ho
  rw [len,len] at hc
  simp only [provision,plan_eq _ _ _ _ hr,fresh_eq]
  exact ⟨hz,StoredDispatch.add_price hc (le_refl (extra n e p r M))⟩

def run (n p r M : ℕ) (u : Bank) :=
  let A := bus n p M u.size
  let f := frame A n p M u.size
  match f.1 with
  | none => (false,(#[] : Bank),f.2+1)
  | some (e,s,v) =>
    let h := validate A M u s v true 0
    if h.1 then
      let z := provision A n e p r M u
      (z.1,z.2.1,z.2.2+(f.2+h.2+2))
    else (false,(#[] : Bank),f.2+h.2+2)

def bill (n e p r M D : ℕ) :=
  let A := bus n p M D
  charge A n e p r M + (frameFee A+(sites n p*validFee A M+1)+2)

theorem bill_eq (n e p r M D : ℕ) :
    bill n e p r M D =
      StoredAcquire.charge (bus n p M D) n e p r M 0
        (StoredEdge.space n e p r M) (StoredThread.space n e) + extra n e p r M := by
  dsimp only [bill,charge,StoredAcquire.charge,expected]
  rw [Nat.add_right_comm]

set_option maxHeartbeats 2800000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (rows : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (rows i))
    (hi : StoredTraffic.Image 0 M rows u)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hg : StoredAcquire.Graph p M o N u) :
    let z := run n p r M u
    z.1 = true ∧ reply N M rows 0 (blank ((2+p)*n*(bits (bound n M p)+1))) z.2 ∧
      z.2.2 + paid n p (bound n M p) ≤ bill n (Arena.entries N) p r M u.size := by
  let A := bus n p M u.size
  have hb : StoredAcquire.Fits A n p M u.size := bus_spec _ _ _ _
  obtain ⟨hz,hc⟩ := provision_spec o hn rows hm hw hi hr hp ha hg hb.stop
  have hv := StoredAcquire.weights_ok hb.base rows hi hw
  have hf : frame A n p M u.size =
      (some (Arena.entries N,sites n p,front n p M),frameFee A) := by
    rw [hg.length] at hb ⊢
    exact StoredAcquire.frame_ok hb
  unfold A at hf hv
  simp only [run,hf,hv,ite_true]
  exact ⟨hz,StoredDispatch.add_price hc le_rfl⟩

end DyadicRank.StoredCapacity
