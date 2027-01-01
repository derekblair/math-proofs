import MathProofs.DyadicRank.MomentLevelPass
import MathProofs.DyadicRank.MomentLevelBuild
import MathProofs.DyadicRank.MomentShoreBits

/-! One directory for all primes. The charge includes its construction
and the logical program writer. Enumerating the slates, generating the
formula and physical storage of the tables are separate obligations. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
open Route (Input)
open MomentShore (rowsPrice multiplier)
variable {n p r q : ℕ}

def write (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let a := directory o N
  let f := compile N o p a.1
  let y := MomentSingle.writeProgram f.size M f w old
  (y.1,a.2+y.2)

theorem write_eq (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := MomentShore.write o N M w old
    write o N M w old = (y.1,(directory o N).2+y.2) := by
  simp only [write,compile_eq N o p (directory_ok o N),MomentShore.write]

def rawPrice (h : ℕ) := h*rate h + packPrice 0 1 h

def vertexPrice (h g u p : ℕ) :=
  h*(addressFee 1 h * Cache.Slots.transfer h h + rate h + packPrice 1 0 h) +
    g*MomentSingle.gatePrice h (h+1+bits g) u p +
      MomentSingle.vertexPrice h (h+1+bits g) u p

def price (n e h g u p : ℕ) :=
  e*rawPrice h + n*vertexPrice h g u p + rowsPrice 0 g h u p

theorem price_eq (n e h g u p : ℕ) :
    charge n e h + rowsPrice n g h u p = price n e h g u p := by
  dsimp only [price,rawPrice,vertexPrice,charge,scan,addressFee,rowsPrice]
  ring

set_option maxHeartbeats 800000 in
theorem write_bound (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (hq : 2^r ≤ q) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧
      y.2 ≤ price n (Arena.entries N) (bits n) (multiplier (bits n) (2+p) q) (bits M) p := by
  obtain ⟨he,hs,hc⟩ := MomentShore.signed_bound o N hn M w hm hw old h hq
  rw [write_eq]
  exact ⟨he,hs,(Nat.add_le_add (directory_cost o N) hc).trans_eq (price_eq _ _ _ _ _ _)⟩

theorem write_small (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    (h : bounded (Sparse.host N) r (depth o) o.vertices) (c : ℕ)
    (hc : 2^r ≤ (bits n+1)^c) :
    let y := write o N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ price n (Arena.entries N) (bits n)
        (multiplier (bits n) (2+p) ((bits n+1)^c)) (bits M) p :=
  write_bound o N hn M w hm hw old h hc

end DyadicRank.MomentLevel
