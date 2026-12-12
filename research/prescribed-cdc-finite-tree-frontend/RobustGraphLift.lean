import CutOnTree
import ClosureBridge

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v} {ht : G.IsTree} {r : V}
variable [∀ v, Fintype (G.neighborSet v)]

theorem unique_stem_child {x : V} (hh : ∀ y, G.Adj r y ↔ y=x) :
    ∀ y, y ∈ children ht r r ↔ y=x := by
  intro y
  rw [children_root, mem_neighborFinset, hh]

private theorem stem_partition {x : V} (hh : ∀ y, G.Adj r y ↔ y=x) :
    (∀ w, Below ht r x w ↔ w≠r) ∧ children ht r r = {x} := by
  classical
  have key := unique_stem_child (ht:=ht) hh
  have hx := ((mem_children _ _ _ _).mp ((key x).mpr rfl)).2
  constructor
  · intro w
    constructor
    · intro hw he
      subst w
      have hle := hw.depth_le
      omega
    · intro h
      obtain ⟨y,hy,hb⟩ := (below_root ht r w).first_step h.symm
      obtain rfl := (key y).mp hy
      exact hb
  · ext y
    simpa using key y

theorem lift_glued_stem (m : V → L) (marks : L → Bool)
    {x : V} {t : Branch V} (shape : Shape ht r x t)
    (hh : ∀ y, G.Adj r y ↔ y=x) {n : Nat}
    (hc : GluedRealizes marks (.leaf (m r)) (relabel m t) n) :
    ∃ side : V → Bool, belowCut ht r r side=n ∧
      ∀ y, G.degree y=1 → side y=marks (m y) := by
  classical
  obtain ⟨a,b,k,l,ha,hb,rfl⟩ := hc
  cases ha
  obtain ⟨e,ex,ec,em⟩ := shape.liftCut m marks hb
  obtain ⟨dset,dc⟩ := stem_partition (ht:=ht) hh
  let s (w : V) := if w=r then marks (m r) else e w
  have sr : s r = marks (m r) := by simp [s]
  have same (w : V) (hw : Below ht r x w) : s w=e w := by
    simp [s,(dset w).mp hw]
  have sx := same x (.refl _)
  have pd : downSet ht r r = insert r (downSet ht r x) := by
    ext y
    rw [mem_downSet,Finset.mem_insert,mem_downSet,dset]
    by_cases h : y=r <;> simp [h,below_root]
  have hnr : r ∉ downSet ht r x := by rw [mem_downSet,dset]; exact fun h => h rfl
  refine ⟨s,?_,?_⟩
  · have hn : belowCut ht r r s = cutAt ht r s r + belowCut ht r x s := by
      unfold belowCut
      rw [pd,Finset.sum_insert hnr]
    rw [hn,belowCut_congr same,ec]
    unfold cutAt
    rw [dc,Finset.sum_singleton,sr,sx,ex]
    omega
  · intro y hy
    by_cases hy' : y=r
    · subst y; exact sr
    · have hb' := (dset y).mpr hy'
      have hk := children_card_succ ht (Ne.symm hy')
      have hleaf := shape.leaf_iff.mpr ⟨hb',by omega⟩
      exact (same _ hb').trans (em _ hleaf)

/-- An oriented physical cut bound for degree-one vertices grouped by
marks implies the abstract finite-profile robustness predicate. -/
theorem robust_of_oriented_cuts (m : V → L)
    {x : V} {t : Branch V} (shape : Shape ht r x t)
    (hh : ∀ y, G.Adj r y ↔ y=x)
    (legit : ∀ (marks : L → Bool) (side : V → Bool),
      (∃ i j, marks i ≠ marks j) →
      (∀ y, G.degree y=1 → side y=marks (m y)) →
      4 ≤ belowCut ht r r side) :
    Robust (.leaf (m r)) (relabel m t) := by
  intro marks neg n h
  obtain ⟨side,hn,hs⟩ := lift_glued_stem m marks shape hh h
  rw [←hn]
  exact legit marks side neg hs

#print axioms lift_glued_stem
#print axioms robust_of_oriented_cuts
end MarkedTreeCut.TreeOrientation
