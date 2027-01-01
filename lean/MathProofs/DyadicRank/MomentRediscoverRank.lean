import MathProofs.DyadicRank.MomentRediscoverRun
import MathProofs.DyadicRank.MomentRediscoverMinor

/-! The extra comparison preserves every previous sufficient
condition. A certificate affects the proof alone. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Batch (bits)
open MomentLocal (quota quota_base reduced)
open MomentWire (Cells)
open MomentTwin (Undirected)
open MomentTrace (VC)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M c v : ℕ} {N : Input n} {w : Rows n p} {o : Order (Fin n)}
  {L T : Finset (Fin n)}

theorem open_units (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : (panel (reduced N M w)).volume ≤ c * quota n (Arena.entries N) r p) :
    units o N M w ≤ (2+c)*quota n (Arena.entries N) r p := by
  obtain ⟨hu,he⟩ := quota_base n (Arena.entries N) hr hp
  dsimp only [units]
  rw [Nat.add_mul 2 c]
  exact Nat.add_le_add (by omega) ((min_le_left _ _).trans h)

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells)
    (r c : ℕ) : Prop :=
  ((run o N M w s).1 ≠ none ↔ request o N M w ≤ s.length) ∧ Correct o N M w s ∧
    (run o N M w s).2 + request o N M w ≤
      c*quota n (Arena.entries N) r p * jointRate (bits n) (bits M) p

theorem of_units (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) (h : units o N M w ≤ c*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s r c := by
  have hpos : 0 < p := by omega
  exact ⟨run_iff o N w hm hw hpos s,(run_spec o N hn M w hm hw hpos s).1,
    (joint o N hn M w hm hw hpos s).trans (Nat.mul_le_mul_right _ h)⟩

theorem inherited (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : MomentFusion.Eligible o N M w r) (s : Cells) :
    Priced o N M w s r (2+3*MomentTransfer.loss (2+p)) :=
  of_units hn hm hw hp ((units_le o N M w).trans (MomentFusion.count_bound hr hp h)) s

theorem fast (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hv : 10*v + p/2 ≤ 5*p)
    (hu : Undirected N) (ha : Across (reduced N M w) L T)
    (hl : (cut (Sparse.host N) L T).rank ≤ r) (hb : (cut (Sparse.host N) T L).rank ≤ r)
    (hx : VC (MomentTrace.rows N L T) v) (hy : VC (MomentTrace.rows N T L) v) (s : Cells) :
    Priced o N M w s r (2+coefficient v) :=
  of_units hn hm hw hp (open_units o hr hp (cut_price (Arena.entries N) hr hv
    (s := MomentPrune.selected N M w) hu ha hl hb hx hy)) s

theorem blocks (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hu : Undirected N) (ha : Across (reduced N M w) L T)
    (hl : (cut (Sparse.host N) L T).rank ≤ r) (hb : (cut (Sparse.host N) T L).rank ≤ r)
    (hx : Blocks (MomentTrace.rows N L T)) (s : Cells) :
    Priced o N M w s r 51 := by
  have he : (MomentObstruction.alphabet N L T).card ≤ 2*r^1+1 := by
    rw [pow_one]
    exact Blocks.alphabet_le hu hx hl hb
  have ht := trace_price (c := 2) (A := MomentObstruction.alphabet N L T)
    (Arena.entries N) hr (by omega : 10*1 + p/2 ≤ 5*p)
    (s := MomentPrune.selected N M w) hu (Finset.mem_insert_self _ _) he
    ha.outgoing (ha.incoming hu)
  exact of_units hn hm hw hp (open_units o hr hp ht) s

theorem covered (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hv : 10*v + p/2 ≤ 5*p) (hu : Undirected N)
    {D : Finset (Region n)} (hl : Covers (reduced N M w) D)
    (hb : Covers (MomentPrune.prune (reverseMasks (MomentPrune.selected N M w)) N) D)
    (R V : Region n → ℕ)
    (hR : ∀ a ∈ D, (cut (Sparse.host N) a.1 a.2).rank ≤ R a)
    (hV : ∀ a ∈ D, VC (MomentTrace.rows N a.1 a.2) (V a))
    (hs : (∑ a ∈ D, MomentTrace.bound (R a) (V a)) ≤ c*r^v) (s : Cells) :
    Priced o N M w s r (2+(3*c+1)^2) :=
  of_units hn hm hw hp (open_units o hr hp (cover_price (Arena.entries N) hr hv
    (s := MomentPrune.selected N M w) hu hl hb R V hR hV hs)) s

end DyadicRank.MomentRediscover
