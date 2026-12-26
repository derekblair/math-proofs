import URMPartialNames
import URMEdge

namespace URMForestLift.Reduction
open Numbering Finset
variable {E U : Type} [LinearOrder E] [LinearOrder U]
    {g r h z : Tree E U} {B : Finset U} {w : E → ℚ ×ₗ Bool}
    {l d : List (U × Option E)} {a c : Set E} {q : E → U × U}

/-- Splice the first occurrence block into a common occurrence type. -/
def splice (r : Tree E U) (p : E → U × U) (i : E) :=
  if i ∈ r.edges then r.ends i else p i

theorem Trace.names_inside (tr : Trace w B g l r)
    (child : On g.ends w a (fun e => e ∈ g.edges)) : (↑r.edges : Set E) ⊆ a :=
  fun i hi => child.sub i ((Trace.paths g w B tr).1 hi)

namespace Summary.Bits
variable {b n k m j : ℕ}

namespace RowJoin

/-- Lift this numbered join, including the actual decisions on both
surviving blocks. No independent full or intermediate run is supplied. -/
theorem lift_run (x : Row b n m) (y : Row b k j) (code : ↥(orders x y))
    (tr : Trace w B g l r) (ts : Trace w B h d z)
    (left : On g.ends w a (fun i => i ∈ g.edges))
    (right : On h.ends w c (fun i => i ∈ h.edges))
    (dis : Disjoint a c) (sep : ∀ u ∈ g.vertices, u ∈ h.vertices → u ∈ B)
    (inside : ∀ i ∈ c, (h.ends i).1 ∈ h.vertices ∧ (h.ends i).2 ∈ h.vertices)
    (lg : ∀ i ∈ a, q i = g.ends i) (rh : ∀ i ∈ c, q i = h.ends i)
    (ok : Preserved w a (fun i => i ∈ g.edges))
    (good : Preserved w c (fun i => i ∈ h.edges))
    (view : Presentation (ends x y) (weights x y code) (splice r z.ends) w
      (↑r.edges ∪ ↑z.edges)) :
    ∃ t, On q w (a ∪ c : Set E) t ∧
      (∀ i, t (view.name i).val ↔ decision (ends x y) (weights x y code) i) ∧
      ((combine x y code).isSome = true ↔ Preserved w (a ∪ c) t) := by
  have apart := dis.mono (tr.names_inside left) (ts.names_inside right)
  have lpair (i) (hi : i ∈ r.edges) : splice r z.ends i = r.ends i := if_pos hi
  have rpair (i) (hi : i ∈ z.edges) : splice r z.ends i = z.ends i :=
    if_neg (fun hit => Set.disjoint_left.mp apart hit hi)
  obtain ⟨s,small,copy,test⟩ := view.scan
  obtain ⟨t,run,L,R⟩ := tr.inflate_join ts left right dis sep inside lpair rpair lg rh small
  refine ⟨t,run,?_,?_⟩
  · intro i
    refine Iff.trans ?_ (copy i)
    rcases (view.name i).property with hi|hi
    · exact L.copy tr left _ hi
    · exact R.copy ts right _ hi
  · change (scanSlots x.1 (unionCover (decode x) (decode y)) (rank x y code)
      (weights x y code) (ends x y) (terminals n k x.1)).isSome = true ↔ _
    rw [scanSlots_iff]
    refine test.trans ?_
    rw [union_preserved,union_preserved]
    exact and_congr (L.safe tr left (fun i => (ofLex (w i)).2 = false) ok).symm
      (R.safe ts right (fun i => (ofLex (w i)).2 = false) good).symm

end RowJoin

namespace Edge

/-- The extra scan occurrence has the original name e. The rank and
coverage guard still precedes the selected-loss test. -/
theorem lift_run (x : Row b n m) (i j : Fin b) (take : Bool) (act : Active x i j)
    (tr : Trace w B g l r) (child : On g.ends w a (fun e => e ∈ g.edges))
    (old : ∀ e ∈ a, q e = g.ends e) (ok : Preserved w a (fun e => e ∈ g.edges))
    {e : E} (fresh : e ∉ a) (term : (q e).1 ∈ B ∧ (q e).2 ∈ B)
    (view : Presentation (pairs x i j) (scores x i j take) (splice r q) w
      (↑r.edges ∪ {e})) :
    ∃ t, On q w (insert e a : Set E) t ∧
      (∀ u, t (view.name u).val ↔ decision (pairs x i j) (scores x i j take) u) ∧
      ((branch x i j take).isSome = true ↔
        Permitted x i j take ∧ Preserved w (insert e a) t) := by
  have dis : Disjoint a ({e} : Set E) := Set.disjoint_left.mpr (by
    intro u hu eq
    exact fresh ((Set.mem_singleton_iff.mp eq) ▸ hu))
  have out : Exterior g B (fun u : ↥({e} : Set E) => q u.val) := by
    intro v _ off u
    have eq : u.val = e := u.property
    change (q u.val).1 ≠ v ∧ (q u.val).2 ≠ v
    rw [eq]
    exact ⟨fun k => off (k ▸ term.1),fun k => off (k ▸ term.2)⟩
  have under (u) (hu : u ∈ r.edges) : splice r q u = r.ends u := if_pos hu
  have ext (u) (hu : u ∈ ({e} : Set E)) : splice r q u = q u :=
    if_neg (fun hit => Set.disjoint_left.mp dis (tr.names_inside child hit) hu)
  obtain ⟨s,small,copy,test⟩ := view.scan
  obtain ⟨t,run,R,stay⟩ := tr.inflate child dis out under old ext small
  have rep : Replays g r a s t := R
  have union : insert e a = a ∪ ({e} : Set E) := by ext u; simp [or_comm]
  rw [union]
  refine ⟨t,run,?_,?_⟩
  · intro u
    refine Iff.trans ?_ (copy u)
    rcases (view.name u).property with hu|hu
    · exact rep.copy tr child _ hu
    · exact stay _ hu
  · rw [active_iff x i j take act]
    apply and_congr_right
    intro _
    refine test.trans ?_
    rw [union_preserved,union_preserved]
    refine and_congr (rep.safe tr child (fun i => (ofLex (w i)).2 = false) ok).symm ?_
    exact ⟨fun hs u hu sel => (stay u hu).mpr (hs u hu sel),
      fun ht u hu sel => (stay u hu).mp (ht u hu sel)⟩

end Edge
end Summary.Bits
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.names_inside
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.lift_run
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.lift_run
