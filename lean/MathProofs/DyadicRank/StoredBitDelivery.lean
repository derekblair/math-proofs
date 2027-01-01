import MathProofs.DyadicRank.StoredBitTraffic

/-! Join one linked program per selected prime to signed reconstruction.
Programs, layouts and even the marked input address may vary by prime. -/
namespace DyadicRank.StoredBit
open Heap

structure Job (q : ℕ) where
  base : ℕ
  val : ℕ → ZMod q
  code : List (Op (ZMod q))
  inputs : Finset ℕ
  out : ℕ

namespace Job
variable {q : ℕ}

def charge (j : Job q) := traffic j.base j.val j.code j.out

def endPos (j : Job q) := (emit j.base j.val j.code).cursor

def legal (j : Job q) := Ready j.base j.val j.inputs j.code ∧
  j.out ∈ live j.base j.val j.inputs j.code

def marked (j : Job q) (i : ℕ) :=
  tangent j.base j.val (fun x => if x = i then j.val x else 0) j.code j.out

def readPin (j : Job q) (i : ℕ) :=
  j.val i * (backward (emit j.base j.val j.code) j.code.length j.out).1 i

theorem read_eq (j : Job q) (h : j.legal) (i : ℕ) (hi : i ∈ j.inputs) :
    j.readPin i = j.marked i := backward_pin h.1 hi h.2

end Job

namespace Shape
variable (s : Shape) (jobs : (q : ℕ) → Job q)

def recover (site : ℕ → ℕ) :=
  signedCRT s.screened s.screen_range.1 s.radius (fun q => (jobs q).readPin (site q))

theorem recover_eq (site : ℕ → ℕ) (z : ℤ) (hz : |z| ≤ s.radius)
    (h : ∀ q ∈ s.screened, (jobs q).legal ∧ site q ∈ (jobs q).inputs ∧
      (jobs q).marked (site q) = (z : ZMod q)) :
    s.recover jobs site = z := by
  refine signedCRT_exact _ _ (fun q hq => (s.screened_fit hq).1.ne_zero)
    _ s.screen_range.2.1 _ z hz ?_
  intro q hq
  obtain ⟨hl, hi, hd⟩ := h q hq
  exact ((jobs q).read_eq hl _ hi).trans hd

/-- All bit positions of the heap, including the end cursor. -/
theorem addressable {Q r t : ℕ} (hr : r ≤ s.n + 1) (ht : t ≤ r ^ s.p)
    (hQ : Q = s.e * r + (s.n + 1) * t)
    (hc : ∀ q ∈ s.screened, (jobs q).endPos ≤ words s.n s.e + s.ledger Q)
    (q : ℕ) (hq : q ∈ s.screened) :
    (jobs q).endPos * s.machine.word < 2 ^ s.machine.address := by
  subst Q
  exact (Nat.mul_le_mul_right _ (hc q hq)).trans_lt (s.cursor_cover hr ht)

/-- The per-prime record traffic is paid from the cursor bound.
All other grouped work is still a local premise. -/
theorem linked_bits (body : ℕ → List ℕ → ℕ) {Q b : ℕ} (hp : 1 ≤ s.p)
    (hn : s.n + 1 ≤ Q) (he : s.e ≤ Q)
    (hc : ∀ q ∈ s.screened, (jobs q).endPos ≤ words s.n s.e + s.ledger Q)
    (hb : ∀ q ∈ s.screened, ∀ w : List ℕ, w.length = s.p → restricted w →
      body q w ≤ b * Q * s.logSize ^ (s.p + 2)) :
    s.budget (fun q => (jobs q).charge) body * s.tariff ≤
      (factor s.p (1 + 4 * ledgerFactor s.p) b * (600 * (16 * heapFactor s.p) ^ 7)) *
        Q * s.logSize ^ (s.p + 10) :=
  s.budget_bits _ body hp (by omega : 1 ≤ Q)
    (fun q hq => s.traffic_bound hn he (jobs q).out (hc q hq)) hb

end Shape
end DyadicRank.StoredBit
