import URMCutGlue
import URMOriginalLift

namespace URMForestLift.Reduction.Cut
open Finset URMTreewidth
variable {B I V : Type}

/-- Union on original names. Each child colors its entire ambient
type, but only colors inside its own region need to be copied. -/
theorem glue_union (q : I → V × V) (w : I → Score) (A D : Set I)
    (p : B → V) (X Y : Set V) (dis : Disjoint A D)
    (inside : ∀ i ∈ A, (q i).1 ∈ X ∧ (q i).2 ∈ X)
    (other : ∀ i ∈ D, (q i).1 ∈ Y ∧ (q i).2 ∈ Y)
    (mem : ∀ x, p x ∈ X) (sep : ∀ z ∈ X, z ∈ Y → ∃ x, p x = z) :
    Glue ⟨q,w,A⟩ p ⟨q,w,D⟩ p ⟨q,w,(A ∪ D : Set I)⟩ p id id := by
  classical
  constructor
  · intro a b
    exact ⟨fun i => if i ∈ A then a i else b i,fun _ h => if_pos h,
      fun _ h => if_neg (fun ha => Set.disjoint_left.mp dis ha h)⟩
  intro t d c
  constructor
  · rintro ⟨f,hf,hc⟩
    exact ⟨⟨f,fun i hi => hf i (.inl hi),hc⟩,⟨f,fun i hi => hf i (.inr hi),hc⟩⟩
  · rintro ⟨⟨f,hf,hc⟩,⟨g,hg,hd⟩⟩
    let h := fun z => if z ∈ X then f z else g z
    have left (z) (hz : z ∈ X) : h z = f z := if_pos hz
    have right (z) (hz : z ∈ Y) : h z = g z := by
      by_cases hx : z ∈ X
      · obtain ⟨x,rfl⟩ := sep z hx hz
        exact (left _ hx).trans ((hc x).trans (hd x).symm)
      · exact if_neg hx
    refine ⟨h,?_,fun x => (left _ (mem x)).trans (hc x)⟩
    intro i hi ge
    change flip (h (q i).1) (h (q i).2) = _
    rcases hi with hi|hi
    · rw [left _ (inside i hi).1,left _ (inside i hi).2]
      exact hf i hi ge
    · rw [right _ (other i hi).1,right _ (other i hi).2]
      exact hg i hi ge

variable [LinearOrder V] [Fintype V] {G : SimpleGraph V} {t : ℕ}
    {l r : NiceTD V} (M : Finset (Sym2 V)) (ρ : V → ℚ)

noncomputable def original (td : NiceTD V) : Net (Sym2 V) V :=
  ⟨Graph.ends,(Graph.data M ρ).weight,Graph.inputsAt M td⟩

theorem glue_original (h : (NiceTD.join l r).SubtreeValid G t) :
    let p := fun x : ↥(Graph.boundary M l) => x.val
    Glue (original M ρ l) p (original M ρ r) p (original M ρ (.join l r)) p id id := by
  have union : Graph.inputsAt M (.join l r) = Graph.inputsAt M l ∪ Graph.inputsAt M r := by
    simp only [Graph.inputsAt,NiceTD.introEdges,coe_union,Graph.live,Piece.inducedUnion]
  unfold original
  rw [union]
  refine glue_union _ _ _ _ _ (Graph.ground M l) (Graph.ground M r) ?_
    (Graph.inputs_inside h.2.2.2.1) (Graph.inputs_inside h.2.2.2.2) ?_ ?_
  · exact Set.disjoint_left.mpr fun _ hl hr => disjoint_left.mp h.2.2.1 hl.1 hr.1
  · intro x
    obtain ⟨bag,sat⟩ := mem_inter.mp x.property
    exact mem_inter.mpr ⟨NiceTD.bag_subset_allVerts l bag,sat⟩
  · intro z hl hr
    have hit := h.2.1 (mem_inter.mpr ⟨(mem_inter.mp hl).1,(mem_inter.mp hr).1⟩)
    exact ⟨⟨z,mem_inter.mpr ⟨hit,(mem_inter.mp hl).2⟩⟩,rfl⟩

theorem original_safe (td : NiceTD V) {s : Sym2 V → Prop}
    (run : On Graph.ends (Graph.data M ρ).weight (Graph.inputsAt M td) s) :
    Safe (original M ρ td) ↔ Numbering.Preserved (Graph.data M ρ).weight
      (Graph.inputsAt M td) s := safe_iff (original M ρ td) run

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.glue_union
#print axioms URMForestLift.Reduction.Cut.glue_original
#print axioms URMForestLift.Reduction.Cut.original_safe
