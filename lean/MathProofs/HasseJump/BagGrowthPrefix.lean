import MathProofs.HasseJump.BagIncidenceTapeJoint
import MathProofs.HasseJump.BagEnlarge

/-! # Exposing one more vertex in an incidence question

Keep the original vertex set throughout. The new edges are all incident
to the vertex just exposed. Only the low end of the width scale needs
special treatment, since the incidence transformation preserves tests
at budgets two and higher.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Finset

section
variable {n : ℕ} {G H : Fin n → Fin n → Prop} {k : ℕ}

private theorem contains_centre (a : Fin n) (T : BagTree (Fin n))
    (p : BagTree.Path) {x : Fin n} (hx : x ∈ (BagTree.enlarge a T).look p) :
    a ∈ (BagTree.enlarge a T).look p := by
  have here (b : List (Fin n)) : a ∈ (if a ∈ b then b else a :: b) := by
    split
    · assumption
    · exact List.mem_cons_self
  induction T generalizing p with
  | tip b =>
    cases p with
    | nil => exact here b
    | cons => exact (List.not_mem_nil hx).elim
  | fork b l r il ir =>
    cases p with
    | nil => exact here b
    | cons bit p =>
      cases bit
      · exact il p hx
      · exact ir p hx

/-- Inserting any part of a star raises treewidth by at most one. -/
theorem star (a : Fin n) (old : TreewidthLE G k)
    (changeEdge : ∀ x y, H x y → G x y ∨ x = a ∨ y = a) : TreewidthLE H (k+1) := by
  obtain ⟨T,h,_⟩ := short_iff.mp old
  have v := BagTree.enlarge_valid a h
  suffices ok : BagTree.Valid H (BagTree.enlarge a T) (k+1) from ok.treewidth
  refine ⟨⟨v.full.distinct,v.full.inside,v.full.home,?_⟩,v.small⟩
  intro x hx y hy xy
  rcases changeEdge x y xy with e | rfl | rfl
  · exact v.full.edge x hx y hy e
  · obtain ⟨p,hp⟩ := v.full.home y hy
    exact ⟨p,contains_centre _ T p hp.here,hp.here⟩
  · obtain ⟨p,hp⟩ := v.full.home x hx
    exact ⟨p,hp.here,contains_centre _ T p hp.here⟩

private theorem empty_fit (none : ∀ x y, ¬ G x y) : TreewidthLE G 2 := by
  classical
  let t := fun x y : Fin n => decide (x = y)
  have eq (x y) : t x y ↔ x = y := decide_eq_true_iff
  have ok : Frontier.Valid G t 2 := by
    refine ⟨fun x => (eq x x).mpr rfl,?_,?_,?_,fun x y e => (none x y e).elim,?_⟩
    · intro x y z xy yz
      exact (eq x z).mpr (((eq x y).mp xy).trans ((eq y z).mp yz))
    · intro x y xy _
      exact (eq x y).mp xy
    · intro x y z xy xz
      exact .inl ((eq y z).mpr (((eq x y).mp xy).symm.trans ((eq x z).mp xz)))
    · intro x
      have sub : bag G t x ⊆ {x} := fun y m =>
        mem_singleton.mpr ((eq x y).mp ((Frontier.mem _ _ _ _).mp m).1).symm
      exact (card_le_card sub).trans (by simp)
  obtain ⟨D,_⟩ := Frontier.sound _ _ _ ok
  exact ⟨D⟩

end

variable (P : ShortOrder)

def exposed (r x y : ℕ) : Bool :=
  Pairs.edge P.val x y && decide (x < r) && decide (y < r)

def graph (r : ℕ) := relation (exposed P r) P.val.code.N

def lifted (r : ℕ) : ShortOrder := lower (exposed P r) P.val.code.N

noncomputable def actual (Q : ShortOrder) := treewidth (HasseAdj Q.val.code.rel)

noncomputable def score (r : ℕ) := max 2 (actual (lifted P r))

theorem actual_iff (Q : ShortOrder) (k : ℕ) :
    actual Q ≤ k ↔ TreewidthLE (HasseAdj Q.val.code.rel) k := by
  rw [actual,BagTree.treewidth_le_iff,BagTree.shortBit_iff]

theorem graph_iff (r : ℕ) (x y : Fin P.val.code.N) :
    graph P r x y ↔ HasseAdj P.val.code.rel x y ∧ x.val < r ∧ y.val < r := by
  simp only [graph,relation,exposed,Bool.and_eq_true,decide_eq_true_eq,Pairs.edge_iff,and_assoc]

theorem score_iff (r : ℕ) {k : ℕ} (room : 2 ≤ k) :
    score P r ≤ k ↔ TreewidthLE (graph P r) k := by
  rw [score,max_le_iff,and_iff_right room,actual_iff,lifted,lower_iff _ _ room] <;> rfl

theorem initial_score : score P 0 = 2 := by
  refine le_antisymm ((score_iff P 0 le_rfl).mpr (empty_fit ?_)) (le_max_left _ _)
  intro x y e
  exact Nat.not_lt_zero _ ((graph_iff P 0 x y).mp e).2.1

theorem full_iff {k : ℕ} (room : 2 ≤ k) :
    score P P.val.code.N ≤ k ↔ TreewidthLE (HasseAdj P.val.code.rel) k := by
  have eq : graph P P.val.code.N = HasseAdj P.val.code.rel := by
    funext x y
    exact propext ((graph_iff P _ x y).trans
      ⟨fun h => h.1,fun e => ⟨e,x.isLt,y.isLt⟩⟩)
  rw [score_iff P _ room,eq]

theorem monotone_score : Monotone (score P) := by
  intro r s le
  have room : 2 ≤ score P s := le_max_left _ _
  refine (score_iff P r room).mpr (Completion.restrictWidth ?_
    ((score_iff P s room).mp le_rfl))
  intro x y e
  obtain ⟨xy,hx,hy⟩ := (graph_iff P r x y).mp e
  exact (graph_iff P s x y).mpr ⟨xy,hx.trans_le le,hy.trans_le le⟩

theorem step_bound (r : ℕ) : score P (r+1) ≤ score P r + 1 := by
  have room : 2 ≤ score P r := le_max_left _ _
  have fit := (score_iff P r room).mp le_rfl
  by_cases inside : r < P.val.code.N
  · refine (score_iff P (r+1) (room.trans (Nat.le_succ _))).mpr (star ⟨r,inside⟩ fit ?_)
    intro x y e
    obtain ⟨xy,hx,hy⟩ := (graph_iff P (r+1) x y).mp e
    by_cases a : x.val = r
    · exact .inr (.inl (Fin.ext a))
    by_cases b : y.val = r
    · exact .inr (.inr (Fin.ext b))
    exact .inl ((graph_iff P r x y).mpr ⟨xy,by omega,by omega⟩)
  refine Nat.le_succ_of_le ((score_iff P (r+1) room).mpr (Completion.restrictWidth ?_ fit))
  intro x y e
  exact (graph_iff P r x y).mpr ⟨((graph_iff P (r+1) x y).mp e).1,
    x.isLt.trans_le (not_lt.mp inside),y.isLt.trans_le (not_lt.mp inside)⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
