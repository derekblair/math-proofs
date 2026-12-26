import URMCutMove
import URMGuidedSolver

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits URMTreewidth Numbering
variable {V : Type} [LinearOrder V] [Fintype V] {t n m : ℕ} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {td : NiceTD V} {f : V → Fin (t+1)}
    {x : Row (t+1) n m} {ρ σ : V → ℚ} {φ : ℚ ↪o ℚ}

def slots (M : Finset (Sym2 V)) (td : NiceTD V) (f : V → Fin (t+1)) :=
  fun v : ↥(Graph.boundary M td) => f v.val

/-- The discrete invariant is independent of all rank choices. -/
structure Ready (M : Finset (Sym2 V)) (td : NiceTD V)
    (f : V → Fin (t+1)) (x : Row (t+1) n m) : Prop where
  clean : Clean x
  active : ∀ v ∈ td.bag, x.1 (f v) = true ↔ v ∈ satVerts M
  cover : ∀ i, x.1 i = true → ∃ v : ↥(Graph.boundary M td), f v.val = i

/-- Every live value comes from an original active vertex, including
values invisible to terminal path queries. The rank condition on a
pair starts at its own edge introduction. -/
structure Rep (M : Finset (Sym2 V)) (td : NiceTD V)
    (f : V → Fin (t+1)) (x : Row (t+1) n m) (ρ : V → ℚ) (φ : ℚ ↪o ℚ) : Prop where
  safe : Safe (original M ρ td)
  paired : ∀ a b, s(a,b) ∈ td.introEdges → s(a,b) ∈ M → ρ a = ρ b
  ranks : ∀ v ∈ Graph.boundary M td, scale φ (vertexRank x (f v)) = ρ v
  view : cuts (rowNet x φ) (side (slots M td f) n) =
    cuts (original M ρ td) (fun v : ↥(Graph.boundary M td) => v.val)
  origin : readRanks x φ ⊆ (Graph.ground M td).image ρ

def Realized (M : Finset (Sym2 V)) (td : NiceTD V) (f : V → Fin (t+1))
    (x : Row (t+1) n m) := ∃ ρ φ, Rep M td f x ρ φ

theorem Rep.paths (a : Rep M td f x ρ φ) (w : Score)
    {u v : V} (hu : u ∈ Graph.boundary M td) (hv : v ∈ Graph.boundary M td) :
    reaches (rowNet x φ) w (.inl (f u)) (.inl (f v)) ↔ reaches (original M ρ td) w u v :=
  (cuts_eq ..).mp a.view w ⟨u,hu⟩ ⟨v,hv⟩

theorem Ready.hit (a : Ready M td f x) (v : ↥(Graph.boundary M td)) :
    x.1 (slots M td f v) = true :=
  (a.active _ (mem_inter.mp v.property).1).mpr (mem_inter.mp v.property).2

theorem Rep.replace (a : Rep M td f x ρ φ) (h : td.SubtreeValid G t)
    (eq : ∀ v ∈ Graph.ground M td, σ v = ρ v) : Rep M td f x σ φ := by
  have scores (i) (hi : (original M ρ td).used i) :
      (original M ρ td).score i = (original M σ td).score i := by
    obtain ⟨l,r⟩ := Graph.inputs_inside (M := M) h i hi
    simp only [original,Graph.data,Piece.scored,eq _ l,eq _ r]
  obtain ⟨safe,view⟩ := change_scores (B := ↥(Graph.boundary M td)) (original M ρ td) scores
  refine ⟨safe.mp a.safe,?_,?_,a.view.trans (view _),?_⟩
  · intro u v he hm
    obtain ⟨l,r⟩ := NiceTD.endpoints_mem_allVerts h he
    rw [eq u (mem_inter.mpr ⟨l,mem_satVerts.mpr ⟨_,hm,by simp⟩⟩),
      eq v (mem_inter.mpr ⟨r,mem_satVerts.mpr ⟨_,hm,by simp⟩⟩)]
    exact a.paired u v he hm
  · intro v hv
    obtain ⟨bag,sat⟩ := mem_inter.mp hv
    exact (a.ranks v hv).trans (eq v (mem_inter.mpr
      ⟨NiceTD.bag_subset_allVerts td bag,sat⟩)).symm
  · rw [image_congr eq]
    exact a.origin

theorem Rep.shift (a : Rep M td f x ρ φ) (fit : Program.InjectiveOnBag td.bag f)
    (θ : ℚ ↪o ℚ) : Rep M td f x (θ ∘ ρ) (φ.trans θ) := by
  have full : original M (θ ∘ ρ) td = rescore (original M ρ td) (Piece.move θ) := by
    unfold original Graph.data
    rw [Piece.move_score] <;> rfl
  have inj : Function.Injective (side (slots M td f) n) := by
    intro i j h
    exact Subtype.ext (fit i.val (mem_inter.mp i.property).1 j.val
      (mem_inter.mp j.property).1 (Sum.inl.inj h))
  refine ⟨?_,fun u v he hm => congrArg θ (a.paired u v he hm),
    fun v hv => congrArg θ (a.ranks v hv),?_,?_⟩
  · rw [full]
    exact move_safe _ θ a.safe
  · rw [full]
    exact move_cuts _ _ _ _ a.view inj Subtype.val_injective (Piece.move_strict θ).monotone
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hit : φ (i : ℚ) ∈ readRanks x φ := mem_image.mpr ⟨i,hi,rfl⟩
    obtain ⟨v,hv,e⟩ := mem_image.mp (a.origin hit)
    exact mem_image.mpr ⟨v,hv,congrArg θ e⟩

/-- Retarget all stored indices. The order embedding acts on hidden
ranks too, so no interior endpoint has to be assigned a rank afresh. -/
theorem Realized.on_scale (a : Realized M td f x) (fit : Program.InjectiveOnBag td.bag f)
    (ψ : ℚ ↪o ℚ) : ∃ σ, Rep M td f x σ ψ := by
  obtain ⟨ρ,φ,rep⟩ := a
  let r := fun i => ((x.2.2.2.2 i).val : ℚ)
  obtain ⟨θ,same⟩ := Piece.align (φ ∘ r) (ψ ∘ r) (by
    intro i j
    simp only [Function.comp_apply,φ.le_iff_le,ψ.le_iff_le])
  have moved := rep.shift fit θ
  have rows : rowNet x ψ = rowNet x (φ.trans θ) := by
    have scores : scaled ψ ∘ segment x = scaled (φ.trans θ) ∘ segment x := by
      funext i
      change toLex (ψ (r (.inr i)),!x.2.2.2.1 i) =
        toLex (θ (φ (r (.inr i))),!x.2.2.2.1 i)
      exact congrArg (fun v : ℚ => toLex (v,!x.2.2.2.1 i)) (same (.inr i)).symm
    rw [rowNet,rowNet,scores]
  refine ⟨θ ∘ ρ,moved.safe,moved.paired,?_,?_,?_⟩
  · exact fun v hv => (same (.inl (f v))).symm.trans (moved.ranks v hv)
  · rw [rows]
    exact moved.view
  · have eq : readRanks x ψ = readRanks x (φ.trans θ) := by
      rw [readRanks_eq,readRanks_eq]
      exact image_congr (fun i _ => (same (token x.1 i)).symm)
    rw [eq]
    exact moved.origin

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.Rep.paths
#print axioms URMForestLift.Reduction.Cut.Ready.hit
#print axioms URMForestLift.Reduction.Cut.Rep.replace
#print axioms URMForestLift.Reduction.Cut.Rep.shift
#print axioms URMForestLift.Reduction.Cut.Realized.on_scale
