import MathProofs.DyadicRank.MomentFiveRun
import MathProofs.DyadicRank.MomentTicketMixed

/-! Bound the charge on raw directed lists by the largest number
of distinct incident labels. No global class bound is required. -/
noncomputable section
namespace DyadicRank.MomentFive
open Batch (bits)
open Finset
open MomentFusion (plan)
open MomentLocal (quota)
open MomentTicket (Cap mixed_cap issues_le)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r c d : ℕ} {o : Order (Fin n)} {N : Input n} {w : Rows n p}

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (z : ℕ) : Prop :=
  ((run o N M w s).1 ≠ none ↔ request o N M w ≤ s.length) ∧ Correct o N M w s ∧
    (run o N M w s).2 + request o N M w ≤ z*jointRate (bits n) (bits M) p

theorem priced {z : ℕ} (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 0 < p) (h : units o N M w ≤ z) (s : Cells) :
    Priced o N M w s z :=
  ⟨run_iff o N w hm hw hp s,(run_spec o N hn M w hm hw hp s).1,
    (joint o N hn M w hm hw hp s).trans (Nat.mul_le_mul_right _ h)⟩

theorem inherited {z : ℕ} (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 0 < p) (h : MomentRediscover.units o N M w ≤ z) (s : Cells) :
    Priced o N M w s z :=
  priced hn hm hw hp ((units_le o N M w).trans h) s

theorem count_le (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (h : Cap (plan N) N d) :
    units o N M w ≤ n+1+Arena.entries N + 3*Arena.entries N*d :=
  Nat.add_le_add_left ((min_le_left _ _).trans (issues_le h)) _

theorem cap_price (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 0 < p) (h : Cap (plan N) N d) (s : Cells) :
    Priced o N M w s (n+1+Arena.entries N + 3*Arena.entries N*d) :=
  priced hn hm hw hp (count_le o M w h) s

theorem rank_price (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (h : Cap (plan N) N d) (hd : d ≤ c*r) (s : Cells) :
    Priced o N M w s ((1+3*c)*quota n (Arena.entries N) r p) := by
  have he := Nat.le_mul_of_pos_right (Arena.entries N) hr
  have hv := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr hp)
  have hb : n+1+Arena.entries N ≤ quota n (Arena.entries N) r p :=
    (Nat.add_le_add hv he).trans_eq (Nat.add_comm _ _)
  have ht : 3*Arena.entries N*d ≤ 3*c*quota n (Arena.entries N) r p := by
    calc
      _ ≤ 3*Arena.entries N*(c*r) := Nat.mul_le_mul_left _ hd
      _ = 3*c*(Arena.entries N*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  refine priced hn hm hw (by omega) ((count_le o M w h).trans ?_) s
  rw [Nat.add_mul 1,Nat.one_mul]
  exact Nat.add_le_add hb ht

theorem neighborhood (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 1 ≤ r) (hu : Undirected N)
    (ha : ∀ a, (cut (Sparse.host N) (N a).toFinset univ).rank ≤ r)
    (hv : ∀ a, MomentTrace.VC (MomentTrace.rows N (N a).toFinset univ) 1) (s : Cells) :
    Priced o N M w s (7*quota n (Arena.entries N) r p) :=
  rank_price (c := 2) o hn hm hw hp hr
    (mixed_cap hu hn (MomentTicket.rank_cap hu ha hv)) (by omega) s

end DyadicRank.MomentFive
