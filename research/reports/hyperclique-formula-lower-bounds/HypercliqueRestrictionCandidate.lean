import Mathlib

/-!
# Hyperclique restrictions for the lower-bound proofs

Candidate formalization. This file has not been compiled on the pinned Lean
toolchain. It has no proposed custom axioms or `sorry` placeholders.
The asymptotic and probabilistic parts are separate.
-/

namespace HypercliqueRestrictionCandidate

universe u v

variable {Color : Type u} {Vertex : Color → Type v}

/-- A face is identified by its color subset. The theorem is independent of
    a cardinality condition on that subset. -/
abbrev Face (s : Finset Color) := {i : Color // i ∈ s}

/-- Read the legal edge corresponding to the indicated colors. -/
def project (a : ∀ i, Vertex i) (s : Finset Color) :
    ∀ i : Face s, Vertex i.val := fun i => a i.val

section Blocking

variable {Scope : Type*} (colors : Scope → Finset Color)

def Blocked
    (live : ∀ i, Vertex i → Prop)
    (blocking : ∀ i, Vertex i → Scope)
    (s : Scope) (e : ∀ i : Face (colors s), Vertex i.val) : Prop :=
  ∃ i : Face (colors s), ¬ live i.val (e i) ∧ blocking i.val (e i) = s

def AllLive (live : ∀ i, Vertex i → Prop) (s : Scope)
    (e : ∀ i : Face (colors s), Vertex i.val) : Prop :=
  ∀ i : Face (colors s), live i.val (e i)

noncomputable def restrictedEdge (live : ∀ i, Vertex i → Prop)
    (blocking : ∀ i, Vertex i → Scope)
    (free exterior : ∀ s, (∀ i : Face (colors s), Vertex i.val) → Prop)
    (s : Scope) (e : ∀ i : Face (colors s), Vertex i.val) : Prop := by
  classical
  exact if AllLive colors live s e then free s e
    else if Blocked colors live blocking s e then False else exterior s e

theorem projection_exact
    (live : ∀ i, Vertex i → Prop)
    (blocking : ∀ i, Vertex i → Scope)
    (incident : ∀ (i : Color) (x : Vertex i), i ∈ colors (blocking i x))
    (free exterior : ∀ s, (∀ i : Face (colors s), Vertex i.val) → Prop)
    (a : ∀ i, Vertex i) :
    (∀ s, restrictedEdge colors live blocking free exterior s (project a (colors s))) ↔
    (∀ i, live i (a i)) ∧ (∀ s, free s (project a (colors s))) := by
  classical
  constructor
  · intro h
    have ha : ∀ i, live i (a i) := by
      intro i
      by_contra hi
      let s := blocking i (a i)
      let j : Face (colors s) := ⟨i, incident i (a i)⟩
      have hbad : Blocked colors live blocking s (project a (colors s)) := by
        exact ⟨j, hi, rfl⟩
      have hnot : ¬ AllLive colors live s (project a (colors s)) := by
        intro hl
        exact hi (hl j)
      simpa only [restrictedEdge, if_neg hnot, if_pos hbad] using h s
    refine ⟨ha, ?_⟩
    intro s
    have hl : AllLive colors live s (project a (colors s)) := fun j => ha j.val
    simpa only [restrictedEdge, if_pos hl] using h s
  · rintro ⟨ha, hfree⟩ s
    have hl : AllLive colors live s (project a (colors s)) := fun j => ha j.val
    simpa only [restrictedEdge, if_pos hl] using hfree s

end Blocking

section Selectors

variable {Scope : Type*} (colors : Scope → Finset Color) (target : Scope)
variable (selected : Scope → Prop)

/-- Every color is observed by at least one selector scope. -/
def Covers : Prop := ∀ i : Color, ∃ s : Scope, selected s ∧ i ∈ colors s

theorem oneHot_unique
    (covers : Covers colors selected)
    (want actual : ∀ i, Vertex i)
    (h : ∀ s, selected s → project actual (colors s) = project want (colors s)) :
    actual = want := by
  funext i
  obtain ⟨s, hs, hi⟩ := covers i
  let j : Face (colors s) := ⟨i, hi⟩
  change project actual (colors s) j = project want (colors s) j
  rw [h s hs]

/-- An indexed test: selected scopes leave exactly the target assignment,
    and the data-face predicate then supplies the value. All unselected,
    nondata edges have value true in the indexing restriction. -/
theorem selector_reads_data
    (covered : Covers colors selected)
    (want : ∀ i, Vertex i)
    (data : (∀ i : Face (colors target), Vertex i.val) → Prop) :
    (∃ a : ∀ i, Vertex i,
        (∀ s, selected s → project a (colors s) = project want (colors s)) ∧
        data (project a (colors target))) ↔
    data (project want (colors target)) := by
  constructor
  · rintro ⟨a, h, hd⟩
    have hEq := oneHot_unique colors selected covered want a h
    simpa only [hEq] using hd
  · intro hd
    exact ⟨want, fun _ _ => rfl, hd⟩

end Selectors

end HypercliqueRestrictionCandidate

#print axioms HypercliqueRestrictionCandidate.projection_exact
#print axioms HypercliqueRestrictionCandidate.selector_reads_data
