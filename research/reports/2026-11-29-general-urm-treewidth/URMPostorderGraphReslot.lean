import URMPostorderGraphVacant
import URMPostorderGraphMachine

/-!
Erase all slot annotations and recompute them by the solver's
top-down rule. The traversal sees only the current bag, not the
original grouping, its junctions or the exterior name lists.
-/
namespace URMSeparator.Slots
open Shape
variable {E : Type} {t : Nat} (f : E → Nat × Nat)

private theorem add_chain (r : Map t) (xs : List Nat) (d : Tree t E) (b : Region)
    (child : Wired f d (fun y => b y ∧ y ∉ xs) r) :
    Wired f (adds r xs d) b r := by
  induction xs generalizing b with
  | nil => simpa [adds] using child
  | cons x xs ih =>
    rw [adds,List.foldr_cons,Wired]
    refine ⟨rfl,ih _ ?_⟩
    have eq : (fun y => (b y ∧ y ≠ x) ∧ y ∉ xs) = (fun y => b y ∧ y ∉ x::xs) := by
      funext y; simp only [List.mem_cons,not_or,and_assoc]
    rw [eq]; exact child

private theorem raise_chain (j used : List Nat) (r : Map t) (d : Tree t E)
    (child : Wired f d (cut j used) r) : Wired f (raise r j used d) (mem j) r := by
  apply add_chain
  have eq : (fun y => mem j y ∧ y ∉ j.filter (fun x => decide (x ∉ used))) = cut j used := by
    funext y; apply propext
    simp only [mem,cut,List.mem_filter,decide_eq_true_eq]; grind
  rw [eq]; exact child

theorem wired (q : Shape E) (out : List Nat) (r : Map t)
    (room : capacity f out q ≤ t+1) :
    Wired f (build f out r q) (cut (q.verts f) out) r := by
  induction q generalizing out r with
  | nil => trivial
  | edge e =>
    let j := distinct [(f e).1,(f e).2]
    have eq : cut ((Shape.edge e).verts f) out = cut j out := by
      funext x; apply propext; exact and_congr_left' distinct_mem.symm
    rw [eq,build]
    apply lower_wired (distinct_nodup _) room
    rw [Wired]
    exact ⟨rfl,rfl,add_chain f _ _ _ _ trivial⟩
  | fork a b ia ib =>
    let j := junction out (a.verts f) (b.verts f)
    let s := assign j out r
    rw [capacity] at room
    obtain ⟨size,sub⟩ := Nat.max_le.mp room
    obtain ⟨ra,rb⟩ := Nat.max_le.mp sub
    have eq : cut (a.verts f ++ b.verts f) out = cut j out := by
      funext x; apply propext
      simp only [cut,j,junction_mem,List.mem_append]; grind
    have l : cut (a.verts f) (out ++ b.verts f) = cut j (a.verts f) := by
      funext x; apply propext
      simp only [cut,j,junction_mem,List.mem_append]; grind
    have u : cut (b.verts f) (out ++ a.verts f) = cut j (b.verts f) := by
      funext x; apply propext
      simp only [cut,j,junction_mem,List.mem_append]; grind
    rw [fork_verts,eq,build]
    apply lower_wired (distinct_nodup _) size
    rw [Wired]
    exact ⟨raise_chain f j _ s _ (l ▸ ia _ s ra),raise_chain f j _ s _ (u ▸ ib _ s rb)⟩

theorem number_wired (q : Shape E) :
    Wired f (number f q) (mem []) (fun _ => 0) := by
  have eq : cut (q.verts f) [] = mem [] := by funext y; simp [cut,mem]
  rw [← eq]
  exact wired f q [] _ (by unfold width; omega)

/-- No pattern on the right uses an incoming slot annotation. -/
def reslot : Tree t E → List Nat → Map t → Tree t E
  | .leaf, _, _ => .leaf
  | .add x _ d, b, r => .add x (r x) (reslot d (b.filter (· != x)) r)
  | .drop x _ d, b, r =>
    let i := fresh (b.map r)
    .drop x i (reslot d (x::b) (restore r x i))
  | .edge e _ _ d, b, r => .edge e (r (f e).1) (r (f e).2) (reslot d b r)
  | .join l v, b, r => .join (reslot l b r) (reslot v b r)

theorem reslot_eq (d : Tree t E) (b : List Nat) (r : Map t)
    (h : Wired f d (mem b) r) : reslot f d b r = d := by
  induction d generalizing b r with
  | leaf => rfl
  | add x i d ih =>
    rw [Wired] at h
    have eq : mem (b.filter (· != x)) = (fun y => mem b y ∧ y ≠ x) := by
      funext y; simp [mem]
    rw [reslot,← h.1,ih _ _ (by rw [eq]; exact h.2)]
  | edge e i j d ih =>
    rw [Wired] at h
    rw [reslot,← h.1,← h.2.1,ih _ _ h.2.2]
  | join l v il iv =>
    rw [Wired] at h
    rw [reslot,il _ _ h.1,iv _ _ h.2]
  | drop x i d ih =>
    rw [Wired] at h
    have vacant : i ∉ b.map r := by
      intro bad
      obtain ⟨y,hy,e⟩ := List.mem_map.mp bad
      exact h.1.1 y hy e
    have eq : fresh (b.map r) = i := by
      unfold fresh
      cases e : (List.finRange (t+1)).find? (fun k => decide (k ∉ b.map r)) with
      | none => exact False.elim (List.find?_eq_none.mp e i (List.mem_finRange i)
          (decide_eq_true vacant))
      | some k =>
        obtain ⟨free,n,hn,atN,all⟩ := List.find?_eq_some_iff_getElem.mp e
        have same : n = k.val := by rw [← atN,List.getElem_finRange]; rfl
        change k = i
        have a : k.val ≤ i.val := by
          apply Nat.le_of_not_gt
          intro lt
          have earlier := all i.val (by omega)
          rw [List.getElem_finRange] at earlier
          change (!decide (i ∉ b.map r)) = true at earlier
          simp [vacant] at earlier
        have c : i.val ≤ k.val := by
          apply Nat.le_of_not_gt
          intro lt
          exact (of_decide_eq_true free) (List.mem_map.mpr (h.1.2 k lt))
        exact Fin.ext (by omega)
    have bag : mem (x::b) = (fun y => y = x ∨ mem b y) := by funext y; simp [mem]
    simp only [reslot,eq,ih (x::b) (restore r x i) (by rw [bag]; exact h.2)]

end URMSeparator.Slots

namespace URMBitRun.Graph
open URMSeparator.Slots

theorem schedule_eq {p w : Nat} (es : List (Row p w)) :
    reslot names (tree es) [] (fun _ => 0) = tree es :=
  reslot_eq names _ _ _ (number_wired names _)

end URMBitRun.Graph

#print axioms URMSeparator.Slots.wired
#print axioms URMSeparator.Slots.number_wired
#print axioms URMSeparator.Slots.reslot_eq
#print axioms URMBitRun.Graph.schedule_eq
