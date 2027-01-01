import MathProofs.DyadicRank.MomentPeelRun
import MathProofs.DyadicRank.MomentFiveFloor

/-! A row with two distinguishable neighbours fails the first
test. In particular every vertex on a triangle fails. If each
active vertex has a failure on itself or a neighbour, peeling
changes neither the units nor the request. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentLocal (reduced root)
open Route (Input)
open Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {x y z : Fin n}

def Diff (N : Input n) (x : Fin n) :=
  ∃ a ∈ N x, ∃ b ∈ N x, ∃ u ∈ N a, u ∉ N b

def Blocked (N : Input n) :=
  ∀ x, N x ≠ [] → Diff N x ∨ ∃ a ∈ N x, Diff N a

theorem triangle (hn : ∀ i, i ∉ N i) (hy : y ∈ N x) (hz : z ∈ N x) (he : z ∈ N y) :
    Diff N x := ⟨y,hy,z,hz,z,he,hn z⟩

theorem differs (h : Diff N x) : ¬ Uniform N x := by
  obtain ⟨a,ha,b,hb,u,hu,hv⟩ := h
  intro he
  apply hv
  rw [← List.mem_toFinset,← he a ha b hb,List.mem_toFinset]
  exact hu

theorem single (h : Blocked N) : ¬ both N (colour N) = true := by
  intro ht
  obtain ⟨x,hx,he⟩ := (live_iff N _ false).mp ((both_iff N _).mp ht).2.1
  obtain ⟨hu,hv⟩ := (peel_iff N x).mp hx
  rcases h x he with hd | ⟨a,ha,hd⟩
  · exact differs hd hu
  · exact differs hd (hv a ha)

theorem unchanged (o : Order (Fin n)) (M : ℕ) (w : Rows n p) (h : Blocked N) :
    units o N M w = MomentFive.units o N M w ∧ request o N M w = MomentFive.request o N M w := by
  rw [units,request,ite_eq_right (single h),ite_eq_right (single h)]
  exact ⟨rfl,rfl⟩

theorem charged (o : Order (Fin n)) {w : Rows n p} (hw : ∀ j, Sieve.small M (w j))
    (h : Blocked N) (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (MomentFusion.plan N).volume)
    (hc : root o (reduced N M w) p < (MomentRediscover.panel (reduced N M w)).volume)
    (s : MomentWire.Cells) (hs : max (space n) (MomentResident.space o (reduced N M w) p) ≤ s.length) :
    min (MomentFive.records N) (root o (reduced N M w) p) ≤ (run o N M w s).2 := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp hs
  have hk := (scan_spec N hl).2.1
  rw [proceed o N M w s hl,route,ite_eq_right (single h)]
  exact (MomentFive.floor o N hw ha hb hc _ (hr.trans_eq hk.size.symm)).trans (Nat.le_add_left _ _)

end DyadicRank.MomentPeel
