import MathProofs.HasseJump.ExpressionExteriorTrack
import MathProofs.HasseJump.ExpressionExteriorJudge

/-! # Encoding the exterior witnesses of a term in context

There are at most k different rows on a support used by a k-term.
The zero digits of the chosen key rule out new colours. A positive
digit identifies the row of an old vertex of that colour.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Coded
open Cuts.Numeric (code)
open Profiles (target)

variable {d : Bool} {p : Poset} {k : ℕ} {t : Term (Fin p.code.N) (Fin k)}

theorem address (h : t.Twins (target d p)) (f : Future (Fin k)) :
    ∃ a ∈ rows k k, (decode k k a).2 = f ∧
      ∀ u : Term (Fin p.code.N) (Fin k), u.verts = t.verts →
        (Assigned d p a u ↔ Tracks (target d p) t u) := by
  classical
  let uses (i : Fin k) := ∃ x ∈ t.verts, t.color x = i
  let label (x : Fin p.code.N) (hx : x ∈ t.verts) : Fin k :=
    ⟨index d p (code t.verts) x.val,(index_lt d p _ hx).trans_le (Cuts.twins_bound h)⟩
  let tags (i : Fin k) : Option (Fin k) :=
    if m : uses i then some (label m.choose m.choose_spec.1) else none
  have covered : (tags,f) ∈ (rows k k).map (decode k k) := by
    rw [rows_eq]
    exact mem_keys (by simp) (by simp) _
  obtain ⟨a,ha,e⟩ := List.mem_map.mp covered
  have val (i : Fin k) : shade a i.val = ((tags i).map fun z => z.val+1).getD 0 := by
    rw [shade_eq ha,e]
  have atVertex (x) (hx : x ∈ t.verts) :
      shade a (t.color x).val = index d p (code t.verts) x.val + 1 := by
    have m : uses (t.color x) := ⟨x,hx,rfl⟩
    rw [val]
    simp only [tags,dif_pos m]
    exact congrArg Nat.succ ((index_eq d p _ m.choose_spec.1 hx).mpr
      ((Cuts.same _).mpr (h _ m.choose_spec.1 x hx m.choose_spec.2)))
  refine ⟨a,ha,congrArg Prod.snd e,?_⟩
  intro u same
  constructor
  · intro pass
    refine ⟨same,?_⟩
    intro x hx
    have hit := pass x hx
    rw [same] at hit
    have live : uses (u.color x) := by
      by_contra no
      simp [val,tags,no] at hit
    obtain ⟨y,hy,c⟩ := live
    rw [← c,atVertex y hy] at hit
    have hx' : x ∈ t.verts := by rwa [← same]
    exact ⟨y,hy,c.symm,(index_eq d p _ hx' hy).mp (Nat.succ.inj hit.symm)⟩
  · intro s x hx
    obtain ⟨y,hy,c,r⟩ := s.witness x hx
    have hx' : x ∈ t.verts := by rwa [← same]
    rw [same,c,atVertex y hy,(index_eq d p _ hx' hy).mpr r]

end HasseJump.Clique.Search.Exterior
