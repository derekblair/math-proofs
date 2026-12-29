import MathProofs.DyadicRank.MomentPackedRun
import MathProofs.DyadicRank.MomentDensityAverageRank

/-! The actual bank, surveys, admission test and signed output
have the same coefficient as the abstract choice of a split. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Finset
open MomentDensity (units request)
open MomentIsland (Closed part)
open MomentLocal (quota)
open MomentTrace (VC)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M l d a b c : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {f : Colour n}

theorem tail (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (s : Cells) (hs : request o N M w ≤ s.length) :
    ∃ z, (run o N M w s).1 = some z ∧ MomentReuse.Keeps (request o N M w) s z.tape := by
  obtain ⟨z,he,_,_,_,hk⟩ := (run_spec o N hn M w hm hw hp s).2.1 hs
  exact ⟨z,he,hk.size,fun j hj => hk.tail j ((MomentDensity.span_le o N M w).trans hj)⟩

theorem covered (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : 1 ≤ d) (hf : MomentDensity.Eligible N d f)
    (hc : d ≤ c*r) (ht : MomentPeel.Cover (part N f true) (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s ((6*c+b)*quota n (Arena.entries N) r p) :=
  priced hn hm hw hp (MomentDensity.covered_units M w hr hp hd hf hc ht ha) s

theorem two_ranks (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hu : Undirected N) (hc : Closed N f)
    (hl : ∀ x, f x = false → (cut (Sparse.host N) (N x).toFinset univ).rank ≤ r)
    (hv : ∀ x, f x = false → VC (MomentTrace.rows N (N x).toFinset univ) 1)
    (hs : bounded (Sparse.host (part N f true)) l (depth o) o.vertices)
    (ha : MomentShelter.factor (2^l-1) p ≤ MomentGrid.rankScale r p) (s : Cells) :
    Priced o N M w s (6*quota n (Arena.entries N) r p) ∧
      ∀ j : ℕ, r = 2^j → Priced o N M w s (4*quota n (Arena.entries N) r p) := by
  obtain ⟨he,hd⟩ := MomentDensity.sharp_ranks (o := o) M w hr hp hn hu hc hl hv hs ha
  exact ⟨priced hn hm hw hp he s,fun j hj => priced hn hm hw hp (hd j hj) s⟩

end DyadicRank.MomentPacked
