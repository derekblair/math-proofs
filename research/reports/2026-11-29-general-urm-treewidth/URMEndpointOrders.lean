import URMSubtreeWitness
import MathProofs.URMTreewidth.Counting

/- The variables of a numeric cell at the root are the active vertices,
not edge names. Collapse exactly the equalities forced by the matching,
preserving both the number of distinct values and their rational ranks. -/
namespace URMForestLift.Reduction.Graph
open URMTreewidth Finset
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)}

def incident (x : ↥(satVerts M)) : ↥M :=
  Classical.choose (show ∃ e : M, x.val ∈ e.val from by
    obtain ⟨e,he,hx⟩ := mem_satVerts.mp x.property
    exact ⟨⟨e,he⟩,hx⟩)

theorem mem_incident (x : ↥(satVerts M)) : x.val ∈ (incident x).val := by
  have h : ∃ e : M, x.val ∈ e.val := by
    obtain ⟨e,he,hx⟩ := mem_satVerts.mp x.property
    exact ⟨⟨e,he⟩,hx⟩
  exact Classical.choose_spec h

def firstEnd (e : ↥M) : ↥(satVerts M) := ⟨(ends e.val).1,(saturated e.property).1⟩

theorem incident_first (h : IsMatching G M) (e : ↥M) : incident (firstEnd e) = e := by
  apply Subtype.ext
  apply h.eq_of_mem_mem (incident (firstEnd e)).property e.property (mem_incident (firstEnd e))
  exact (touch (M := M) (r := fun _ => 0) _ _).mp (.inl rfl)

def expandOrder (h : IsMatching G M) (ω : WeakOrder M) : WeakOrder (satVerts M) :=
  let level := fun x : ↥(satVerts M) => ω.level (incident x)
  have onto : Function.Surjective level := by
    intro j
    obtain ⟨e,rfl⟩ := ω.surj j
    exact ⟨firstEnd e,by simp only [level,incident_first h]⟩
  have le := Fintype.card_le_of_surjective level onto
  { numLevels := ⟨ω.numLevels.val,Nat.lt_succ_of_le (by simpa using le)⟩
    level := level
    surj := onto }

def ranks (ω : WeakOrder (satVerts M)) (x : V) : ℚ :=
  if hx : x ∈ satVerts M then ((ω.level ⟨x,hx⟩).val : ℚ) else 0

theorem expand_ranks (h : IsMatching G M) (ω : WeakOrder M) :
    ranks (expandOrder h ω) = peelRank M ω := by
  funext x
  by_cases hx : x ∈ satVerts M
  · rw [ranks,dif_pos hx]
    exact (peelRank_eq_of_mem h ω (mem_incident (M := M) ⟨x,hx⟩)).symm
  · have no : ¬ ∃ e : M, x ∈ e.val := by
      rintro ⟨e,he⟩
      exact hx (mem_satVerts.mpr ⟨_,e.property,he⟩)
    simp only [ranks,peelRank,dif_neg hx,dif_neg no]

theorem peel_agrees (h : IsMatching G M) (ω : WeakOrder M) : Agrees M (peelRank M ω) := by
  intro x y he
  rw [peelRank_eq_of_mem h ω (e := ⟨s(x,y),he⟩) (by simp),
      peelRank_eq_of_mem h ω (e := ⟨s(x,y),he⟩) (by simp)]

theorem expand_injective (h : IsMatching G M) : Function.Injective (expandOrder h) := by
  intro ω ν eq
  refine WeakOrder.ext (Fin.ext (congrArg (fun a : WeakOrder (satVerts M) => a.numLevels.val) eq)) ?_
  intro e
  have same := congrArg (fun a : WeakOrder (satVerts M) => (a.level (firstEnd e)).val) eq
  change (ω.level (incident (firstEnd e))).val = (ν.level (incident (firstEnd e))).val at same
  rwa [incident_first h] at same

theorem expand_onto (h : IsMatching G M) (ν : WeakOrder (satVerts M))
    (eq : Agrees M (ranks ν)) : ∃ ω, expandOrder h ω = ν := by
  let level := fun e : ↥M => ν.level (firstEnd e)
  have copy (x : ↥(satVerts M)) : level (incident x) = ν.level x := by
    let e := incident x
    have same : ranks ν (firstEnd e).val = ranks ν x.val := by
      have hit : x.val ∈ s((ends e.val).1,(ends e.val).2) := by
        rw [pair]; exact mem_incident x
      rcases Sym2.mem_iff.mp hit with left|right
      · exact congrArg (ranks ν) left.symm
      · exact (eq.at_ends e.property).trans (congrArg (ranks ν) right.symm)
    simp only [ranks,dif_pos (firstEnd e).property,dif_pos x.property] at same
    apply Fin.ext
    exact_mod_cast same
  have onto : Function.Surjective level := by
    intro j
    obtain ⟨x,rfl⟩ := ν.surj j
    exact ⟨incident x,copy x⟩
  have le := Fintype.card_le_of_surjective level onto
  let ω : WeakOrder M :=
    ⟨⟨ν.numLevels.val,Nat.lt_succ_of_le (by simpa using le)⟩,level,onto⟩
  exact ⟨ω,WeakOrder.ext (Fin.ext rfl) fun x => congrArg Fin.val (copy x)⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.mem_incident
#print axioms URMForestLift.Reduction.Graph.incident_first
#print axioms URMForestLift.Reduction.Graph.expand_ranks
#print axioms URMForestLift.Reduction.Graph.peel_agrees
#print axioms URMForestLift.Reduction.Graph.expand_injective
#print axioms URMForestLift.Reduction.Graph.expand_onto
