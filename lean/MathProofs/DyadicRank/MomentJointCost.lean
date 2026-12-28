import MathProofs.DyadicRank.MomentJointAuto
import MathProofs.DyadicRank.MomentJointRank

/-! Conditional rank bounds for the writer which discovers its
own split. The rank parameters below are absent from execute. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentLocal (quota)
open MomentTwin (Undirected)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p d l r c b : ℕ} {o : Order (Fin n)} {N : Input n} {u : Fin n}
  {w : Rows n p} {f : Fin n → Bool}

theorem inherited (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : 1 ≤ d) (hf : MomentDensity.Eligible N d f)
    (hc : d ≤ c*r) {a : ℕ} (ht : MomentPeel.Cover (MomentIsland.part N f true)
      (2+p) 6 (depth o) o.vertices a)
    (ha : a ≤ b*quota n (Arena.entries N) r p) (s : Cells) :
    Priced o N M w s ((6*c+b)*quota n (Arena.entries N) r p) :=
  auto_price hn hm hw hp ((no_loss o N hn M w).trans (MomentDensity.covered_units M w hr hp hd hf hc ht ha)) s

theorem proposed (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (h : propose N 2 = some (u,f)) (hu : Undirected N) (hl : Light (part N u f false) u d)
    (hs : bounded (Sparse.host (part N u f true)) l (depth o) o.vertices)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hd : d ≤ c*r)
    (hb : 3*(MomentDensity.degree (part N u f false) u)^2 ≤ b*quota n (Arena.entries N) r p)
    (ha : MomentShelter.factor (2^l-1) p ≤ MomentGrid.rankScale r p) (s : Cells) :
    Priced o N M w s ((4+3*c+b)*quota n (Arena.entries N) r p) :=
  auto_price hn hm hw hp ((at_hub h o M w).trans
    (ranked (valid_choice h) hu hn hl hs hr hp hd hb ha M w)) s

theorem connected (hn : ∀ x, x ∉ N x) (hs : Undirected N) (hu : Universal N u)
    (he : ∀ x, Universal N x → x = u) (hc : Closed N u f)
    (hp : MomentDensity.Parts (puncture N u) f 2) (ha : Above (puncture N u) 2 f)
    (hb : bounded (Sparse.host (part N u f true)) 2 (depth o) o.vertices)
    (hr : 2^20 ≤ r) (hz : n ≤ 32*r^4) (hl : n*(7*r^3) ≤ Arena.entries N)
    (w : Rows n 3) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Cells) :
    Priced o N M w s (15*(Arena.entries N*r)) := by
  obtain ⟨h,t⟩ := detected (o := o) hn hs hu he hc hp ha hb hr hz hl M w
  exact auto_price hn hm hw le_rfl ((at_hub h o M w).trans t) s

theorem tail (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hp : 3 ≤ p) (s : Cells) (hs : demand o N M w ≤ s.length) :
    ∃ z, (execute o N M w s).1 = some z ∧ MomentReuse.Keeps (demand o N M w) s z.tape := by
  have he : max (reach o N M w) (MomentWire.answerBits n M p) ≤ demand o N M w := by
    unfold reach demand
    cases findHub N with
    | none => exact MomentDensity.span_le o N M w
    | some v => exact span_le o N v M w
  obtain ⟨z,hz,_,_,_,hk⟩ := (execute_spec o N hn M w hm hw hp s).2.1 hs
  exact ⟨z,hz,hk.size,fun j hj => hk.tail j (he.trans hj)⟩

end DyadicRank.MomentJoint
