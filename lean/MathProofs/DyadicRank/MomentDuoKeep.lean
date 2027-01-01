import MathProofs.DyadicRank.MomentDuoBlocks

/-! To keep all arcs of the second call it suffices that its
nonisolated rows reach the degree threshold. Only one middle
weight and the first endpoint weight need be live per vertex. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Finset
open Cache.Slots.Deferred.Direct (probeWeight probeWeight_eq)
open MomentIsland (side)
open MomentLocal (reduced)
open MomentPrune (keep keep_iff selected)
open MomentTwin (Undirected)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M d : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

def Live (o : Order (Fin n)) (N : Input n) (w : Rows n p) : Prop :=
  ∀ x ∈ right o.vertices, (∃ y, y ∈ N x) →
    p ≤ (N x).toFinset.card ∧ w (.inl false) x ≠ 0 ∧ ∃ i : Fin p, w (.inr i) x ≠ 0

theorem kept (hu : Undirected N) (hw : ∀ j, small M (w j)) {x y : Fin n}
    (h : y ∈ N x) (hd : p ≤ (N x).toFinset.card) (hx : w (.inl false) x ≠ 0)
    (hy : ∃ i : Fin p, w (.inr i) y ≠ 0) : keep (selected N M w) x y = true := by
  have ha : 0 < (N y).toFinset.card := card_pos.mpr ⟨x,List.mem_toFinset.mpr ((hu x y).mp h)⟩
  have hb : 0 < (sources N y).card := ha.trans_eq (congrArg card (hu.column y).symm)
  have hv (j : Role p) (z : Fin n) (hz : w j z ≠ 0) : (probeWeight M (w j z)).1 = true := by
    rw [probeWeight_eq (hw j z)]
    exact decide_eq_true hz
  obtain ⟨i,hi⟩ := hy
  refine (keep_iff _ x y).mpr (Or.inl ⟨?_,?_⟩)
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,hv _ _ hx⟩
  · exact mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩,i,hv _ _ hi⟩

theorem unchanged (h : Separate o N d) (hw : ∀ j, small M (w j)) (hv : Live o N w) :
    reduced (half o N true) M w = half o N true := by
  funext x
  unfold reduced MomentPrune.prune
  apply List.filter_eq_self.mpr
  intro y hy
  obtain ⟨hxy,hx⟩ := (MomentIsland.mem_part N (side o) true x y).mp hy
  have ht := (h.1 x y hxy).symm.trans hx
  obtain ⟨hd,hs,_⟩ := hv x ((MomentIsland.side_iff o x).mp hx) ⟨y,hxy⟩
  have hm := (hv y ((MomentIsland.side_iff o y).mp ht) ⟨x,(h.2.1 x y).mp hxy⟩).2.2
  refine kept (MomentIsland.undirected h.1 h.2.1 true) hw hy ?_ hs hm
  rw [MomentIsland.part,ite_eq_left hx]
  exact hd

end DyadicRank.MomentDuo
