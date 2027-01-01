import MathProofs.DyadicRank.MomentTwinOptimal
import MathProofs.DyadicRank.MomentTwinWindow

/-! Use the closed partition to set the diagonal, then rediscover
the final classes. Correctness and the measured cost apply even for
asymmetric inputs. Only optimality requires symmetry. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open MomentTail (window walkPrice)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ}

def mixedWrite (N : Input n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let c := candidate N true
  let a := mark N c.1.left
  let y := autoWrite N a.1 M w old
  (y.1,c.2+a.2+y.2)

def mixedPrice (n e h u r p : ℕ) :=
  findPrice n (e+n) h + markPrice n e h + autoPrice n e h u r p

set_option maxHeartbeats 1200000 in
theorem mixed_tail (N : Input n) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (r : ℕ)
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := mixedWrite N M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ mixedPrice n (Arena.entries N) (bits n) (bits M) r p +
        (units N (mixed N) M w - window n (Arena.entries N) r p)*
          (walkPrice (bits n) (bits M) p + rate (bits n) (bits M) p) := by
  obtain ⟨he,hs,hc⟩ := auto_tail N (mixed N) o hn w hm hw hp r old
  have hf := (discover_spec (uniform N true) (augmented_length N (fun _ => true))).2
  rw [mixedPrice,Nat.add_assoc (findPrice _ _ _ + markPrice _ _ _)]
  exact ⟨he,hs,Nat.add_le_add (Nat.add_le_add hf (mark_eq N (candidate N true).1.left).le) hc⟩

theorem Undirected.units_min {N : Input n} (h : Undirected N) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) {D : Fin n → Bool} {C : Maps n} (hc : C.Valid (augment N D)) :
    units N (mixed N) M w ≤ min C.volume (walks N) :=
  min_le_min (h.optimal hn hc) (MomentPrune.walks_le _ N)

end DyadicRank.MomentTwin
