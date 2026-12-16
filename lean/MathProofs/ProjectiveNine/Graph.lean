import MathProofs.ProjectiveNine.Interval
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace ProjectiveNine
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem Trace.path {x y : V} {S : Finset V} (t : Trace G.Adj x y S)
    (d : x ≠ y) (a : x ∉ S) (b : y ∉ S) :
    ∃ w : G.Walk x y, w.IsPath ∧ w.length = S.card + 1 ∧
      ∀ z, z ∈ w.support → z = x ∨ z = y ∨ z ∈ S := by
  induction t with
  | edge e =>
    exact ⟨.cons e .nil, by simp [Walk.isPath_def,d],by simp,by simp⟩
  | @step i j k L e _ n ih =>
    simp only [mem_insert,not_or] at a b
    obtain ⟨w,p,l,m⟩ := ih (Ne.symm b.1) n b.2
    refine ⟨w.cons e,?_,by simp [l,n],?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨p,fun h => (m i h).elim a.1 (fun q => q.elim d a.2)⟩
    · intro z h
      rw [Walk.support_cons,List.mem_cons] at h
      rcases h with rfl|h
      · exact .inl rfl
      · have := m z h
        simp only [mem_insert]
        tauto

theorem toGraph {R : V → V → Prop} (e : ∀ a b, R a b → G.Adj a b)
    (h : Dyadic R) :
    ∃ x, ∃ w : G.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) := by
  obtain ⟨_,⟨n,x,S,hx,rfl,t⟩,k⟩ := h
  have u := t.map (fun {a b} => e a b)
  cases u with
  | edge g => exact (g.ne rfl).elim
  | @step _ y _ T xy r fresh =>
    have z := (not_or.mp (mt mem_insert.mpr hx)).2
    obtain ⟨w,hw,l,_⟩ := r.path xy.ne.symm fresh z
    have q : (w.cons xy).length = (insert x (insert y T)).card := by
      rw [Walk.length_cons,l,card_insert_of_notMem hx,card_insert_of_notMem fresh]
    refine ⟨x,w.cons xy,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,q.symm ▸ n⟩,?_⟩
    · simpa using hw
    · rw [q]; exact k

end ProjectiveNine
