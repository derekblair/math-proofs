import URMBlockPerm
import URMSchedule

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMTreewidth
variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

def banEdge (a : Input V) (e : Sym2 V) : Input V := { a with allowed := a.allowed.erase e }
def requireEdge (a : Input V) (e : Sym2 V) : Input V := { a with required := insert e a.required }

theorem schedule_masks (a d : Input V) (td : NiceTD V) (f : V → Fin (t+1))
    (w : a.weight = d.weight)
    (same : ∀ e ∈ td.introEdges,
      (e ∈ a.required ↔ e ∈ d.required) ∧ (e ∈ a.allowed ↔ e ∈ d.allowed)) :
    schedule a td f = schedule d td f := by
  induction td generalizing f with
  | leaf => rfl
  | introV v c ih => rw [schedule,schedule,ih f same]
  | forgetV v c ih => simp only [schedule,ih (restore (c.bag.erase v) f v) same]
  | introE x y c ih =>
    obtain ⟨r,s⟩ := same s(x,y) (mem_insert_self _ _)
    rw [schedule,schedule,ih f (fun _ h => same _ (mem_insert_of_mem h)),
      decide_eq_decide.mpr r,decide_eq_decide.mpr s,w]
  | join l r hl hr =>
    rw [schedule,schedule,hl f (fun _ h => same _ (mem_union_left _ h)),
      hr f (fun _ h => same _ (mem_union_right _ h))]

theorem schedule_absent (a : Input V) {e : Sym2 V} (miss : e ∉ td.introEdges)
    (f : V → Fin (t+1)) :
    schedule (banEdge a e) td f = schedule a td f ∧
    schedule (requireEdge a e) td f = schedule a td f := by
  constructor
  · refine schedule_masks (banEdge a e) a td f rfl ?_
    intro i hi
    simp [banEdge,show i ≠ e from fun eq => miss (eq ▸ hi)]
  · refine schedule_masks (requireEdge a e) a td f rfl ?_
    intro i hi
    simp [requireEdge,show i ≠ e from fun eq => miss (eq ▸ hi)]

/-- Split at the unique occurrence of e, before any equal-key collection.
Even if e is forbidden or required the identity holds, with one side empty. -/
theorem split_expansion (a : Input V) (h : td.SubtreeValid G t) {e : Sym2 V}
    (he : e ∈ td.introEdges) (f : V → Fin (t+1)) :
    (Bundle.expand (schedule a td f)).Perm
      (Bundle.expand (schedule (banEdge a e) td f) ++
       Bundle.expand (schedule (requireEdge a e) td f)) := by
  induction td generalizing f with
  | leaf => exact (notMem_empty e he).elim
  | introV x c ih =>
    simp only [schedule,Bundle.expand]
    exact Blocks.through (ih h.2.2 he f) _
  | forgetV x c ih =>
    simp only [schedule,Bundle.expand]
    exact Blocks.through (ih h.2 he (restore (c.bag.erase x) f x)) _
  | introE x y c ih =>
    simp only [schedule,Bundle.expand]
    by_cases eq : s(x,y) = e
    · subst e
      obtain ⟨l,r⟩ := schedule_absent a h.2.2.2.1 f
      rw [l,r]
      apply Blocks.separate
      intro p
      have onlyMasks (req allow : Bool) (w : ℤ) :
          (Bundle.insertEdge (f x) (f y) req allow w p).Perm
            (Bundle.insertEdge (f x) (f y) req false w p ++
              Bundle.insertEdge (f x) (f y) true allow w p) := by
        simp [Bundle.insertEdge]
      have ban : decide (s(x,y) ∈ (banEdge a s(x,y)).allowed) = false := by simp [banEdge]
      have need : decide (s(x,y) ∈ (requireEdge a s(x,y)).required) = true := by simp [requireEdge]
      rw [ban,need]
      exact onlyMasks _ _ _
    · have old := (mem_insert.mp he).resolve_left (Ne.symm eq)
      have no : s(x,y) ∈ (banEdge a e).allowed ↔ s(x,y) ∈ a.allowed := by
        simp [banEdge,eq]
      have yes : s(x,y) ∈ (requireEdge a e).required ↔ s(x,y) ∈ a.required := by
        simp [requireEdge,eq]
      rw [decide_eq_decide.mpr no,decide_eq_decide.mpr yes]
      exact Blocks.through (ih h.2.2.2.2 old f) _
  | join l r hl hr =>
    simp only [schedule,Bundle.expand]
    rcases mem_union.mp he with left|right
    · have miss := disjoint_left.mp h.2.2.1 left
      obtain ⟨no,yes⟩ := schedule_absent a miss f
      rw [no,yes]
      exact Blocks.through (hl h.2.2.2.1 left f) _
    · have miss := disjoint_left.mp h.2.2.1.symm right
      obtain ⟨no,yes⟩ := schedule_absent a miss f
      rw [no,yes]
      apply Blocks.separate
      intro p
      exact Blocks.through (hr h.2.2.2.2 right f) (Bundle.merge p)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.schedule_masks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.schedule_absent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.split_expansion
