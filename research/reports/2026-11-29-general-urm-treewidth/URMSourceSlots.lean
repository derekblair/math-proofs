import URMDecoders

namespace URMForestLift.Reduction.Graph
open Finset URMTreewidth Numbering Summary.Bits
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n k m j : ℕ} {td l d : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ}

def Source.privateSet (L : Source M ρ td) := L.reduced.tree.vertices \ boundary M td

theorem Source.private_mem (L : Source M ρ td) {v : V} (hv : v ∈ L.privateSet) :
    v ∈ td.allVerts ∧ v ∉ td.bag := by
  obtain ⟨mem,off⟩ := mem_sdiff.mp hv
  have old := L.reduced.trace.vertices_subset mem
  rw [L.vertices,ground,mem_inter] at old
  exact ⟨old.1,fun hb => off (mem_inter.mpr ⟨hb,old.2⟩)⟩

/-- Any private enumerations work, so the order in which vertices were
renumbered by earlier output operations need not be the graph order. -/
theorem join_slots (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag l.bag f)
    (u : Fin n ≃ ↥L.privateSet) (v : Fin k ≃ ↥R.privateSet) :
    PartialInjection (decodeSlots (boundary M l) f (fun i => (u i).val) (fun i => (v i).val)) := by
  refine decode_inj (f := f) (B := boundary M l)
    (fun i hi j hj => fit i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
    (fun _ _ eq => u.injective (Subtype.ext eq)) (fun _ _ eq => v.injective (Subtype.ext eq))
    ?_ ?_ ?_
  · exact fun i => (mem_sdiff.mp (u i).property).2
  · intro i
    rw [show boundary M l = boundary M d by rw [boundary,boundary,h.1]]
    exact (mem_sdiff.mp (v i).property).2
  · intro i j eq
    obtain ⟨left,off⟩ := L.private_mem (u i).property
    have right := (R.private_mem (v j).property).1
    exact off (h.2.1 (mem_inter.mpr ⟨left,eq.symm ▸ right⟩))

theorem edge_slots (L : Source M ρ td) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag td.bag f) (u : Fin n ≃ ↥L.privateSet) :
    PartialInjection (decodeSlots (boundary M td) f (fun i => (u i).val) (Fin.elim0 : Fin 0 → V)) := by
  exact decode_inj (f := f) (B := boundary M td)
    (fun i hi j hj => fit i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
    (fun _ _ eq => u.injective (Subtype.ext eq)) (by intro i; exact Fin.elim0 i)
    (fun i => (mem_sdiff.mp (u i).property).2) (fun i => Fin.elim0 i) (fun _ j => Fin.elim0 j)

theorem join_names (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d) :
    Disjoint (↑L.reduced.tree.edges : Set (Sym2 V)) ↑R.reduced.tree.edges := by
  have dis : Disjoint (inputsAt M l) (inputsAt M d) :=
    Set.disjoint_left.mpr (fun _ hl hr => disjoint_left.mp h.2.2.1 hl.1 hr.1)
  exact dis.mono (L.reduced.trace.names_inside L.run) (R.reduced.trace.names_inside R.run)

theorem edge_names {x y : V} (h : (NiceTD.introE x y td).SubtreeValid G t) (L : Source M ρ td) :
    Disjoint (↑L.reduced.tree.edges : Set (Sym2 V)) {s(x,y)} := by
  apply Set.disjoint_left.mpr
  intro i hi he
  have old := (L.reduced.trace.names_inside L.run hi).1
  exact h.2.2.2.1 ((Set.mem_singleton_iff.mp he) ▸ old)

def joinEnum (h : (NiceTD.join l d).SubtreeValid G t)
    (L : Source M ρ l) (R : Source M ρ d)
    (u : Fin m ≃ ↥L.reduced.tree.edges) (v : Fin j ≃ ↥R.reduced.tree.edges) :
    Fin (m+j) ≃ ↥((↑L.reduced.tree.edges : Set (Sym2 V)) ∪ ↑R.reduced.tree.edges) :=
  blocks (join_names h L R) u v

def edgeEnum {x y : V} (h : (NiceTD.introE x y td).SubtreeValid G t) (L : Source M ρ td)
    (u : Fin m ≃ ↥L.reduced.tree.edges) :
    Fin (m+1) ≃ ↥((↑L.reduced.tree.edges : Set (Sym2 V)) ∪ {s(x,y)}) :=
  blocks (edge_names h L) u (singleName s(x,y))

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.Source.private_mem
#print axioms URMForestLift.Reduction.Graph.join_slots
#print axioms URMForestLift.Reduction.Graph.edge_slots
#print axioms URMForestLift.Reduction.Graph.join_names
#print axioms URMForestLift.Reduction.Graph.edge_names
