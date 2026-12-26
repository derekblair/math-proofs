import URMIncLineage
import URMIncIntro
import URMIncForget

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

theorem linked_leaf (h : (NiceTD.leaf : NiceTD V).SubtreeValid G t)
    (M : Finset (Sym2 V)) (w : Sym2 V → ℤ) (ρ : V → ℚ) (f : V → Fin (t+1)) :
    Linked G M w ρ .leaf f (Bundle.start _) := by
  have none (i) (hi : i ∈ inputsAt M .leaf) : False := notMem_empty _ hi.1
  have run : On ends (data M ρ).weight (inputsAt M .leaf) (fun _ => False) :=
    ⟨fun _ h => h.elim,fun _ h => h.elim,fun i hi => (none i hi).elim⟩
  obtain ⟨L,mem⟩ := source_of_run h run (fun i hi => (none i hi).elim)
  have empty : L.g.edges = ∅ := eq_empty_iff_forall_notMem.mpr (fun i => (mem i).mp)
  have zero : 3 * (boundary M .leaf).card = 0 := by simp [boundary,NiceTD.bag]
  have tiny := L.reduced.bounds
  have priv : L.privateSet.card = 0 := by
    unfold Source.privateSet
    exact Nat.eq_zero_of_le_zero ((card_le_card (sdiff_subset (s := L.reduced.tree.vertices)
      (t := boundary M .leaf))).trans (tiny.1.trans_eq zero))
  let x := canonical (initial (t+1))
  let D : RowMap L x f := ⟨(L.privateSet.orderIsoOfFin priv).toEquiv,
    (L.reduced.tree.edges.orderIsoOfFin (Nat.eq_zero_of_le_zero (tiny.2.trans_eq zero))).toEquiv,
    fun i => Fin.elim0 i⟩
  let a : Named M ρ .leaf f x := ⟨L,D,Cut.unitScale,fun i => Fin.elim0 i,
    fun i hi => (notMem_empty _ (mem_inter.mp hi).1).elim,
    fun _ _ he => (notMem_empty _ he).elim⟩
  refine ⟨a,?_⟩
  change Lineage G t M w ρ .leaf f (Bundle.start _) L.g.edges
  rw [empty]
  exact .leaf _

theorem linked_idle (a : Named M ρ td f p.state.2.2)
    (below : Lineage G t M w ρ td f p a.src.g.edges)
    (miss : u ∉ satVerts M) (free : p.state.2.2.1 (f u) = false) :
    Linked G M w ρ (.introV u td) f p := by
  let L := a.src
  have off (s : Finset V) : insert u s ∩ satVerts M = s ∩ satVerts M := by
    ext i
    by_cases eq : i = u <;> simp [eq,miss]
  have bag : boundary M (.introV u td) = boundary M td := off td.bag
  have vs : L.g.vertices = ground M (.introV u td) := L.vertices.trans (off td.allVerts).symm
  let R : Source M ρ (.introV u td) :=
    ⟨L.g,vs,L.pairs,L.run,L.safe,⟨L.reduced.log,L.reduced.tree,
      by rw [bag]; exact L.reduced.trace,by rw [bag]; exact L.reduced.bag,
      by rw [bag]; exact L.reduced.done,by rw [bag]; exact L.reduced.bounds⟩⟩
  have disp : Incidence.Displays p.state.2.2 a.scale (fromBag (boundary M (.introV u td)) f)
      L.reduced.tree (boundary M (.introV u td)) some (data M ρ).weight := by
    rw [bag]
    exact ⟨a.names.priv,a.names.name,fun i => ⟨a.names.incidence i,(a.weights i).symm⟩⟩
  obtain ⟨b,e,ok⟩ := disp
  let parent : Named M ρ (.introV u td) f p.state.2.2 :=
    ⟨R,⟨b,e,fun i => (ok i).1⟩,a.scale,fun i => (ok i).2.symm,
      fun i hi => a.ranks i (bag ▸ hi),a.paired⟩
  exact ⟨parent,.idle a below miss free⟩

theorem linked_add (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) (ready : Cut.Ready M td f p.state.2.2)
    (a : Named M ρ td f p.state.2.2) (below : Lineage G t M w ρ td f p a.src.g.edges)
    (hit : u ∈ satVerts M) (free : p.state.2.2.1 (f u) = false)
    (c : ↥(Introduce.cells p.state.2.2)) (η : ℚ ↪o ℚ)
    (pin : FitsCode p.state.2.2 a.scale p.state.2.2.1 some c.val η)
    (fresh : Cut.scale η (Introduce.value p.state.2.2 (f u) c (.inl (f u))) = ρ u) :
    Linked G M w ρ (.introV u td) f (Bundle.activate (f u) p c) := by
  obtain ⟨R,eq,D,ψ,score,rank⟩ := intro_incidence h a.src fit p.state.2.2 a.names
    a.scale a.weights ready free hit c η pin fresh a.ranks
  refine ⟨⟨R,D,ψ,score,rank,a.paired⟩,?_⟩
  change Lineage G t M w ρ _ _ _ R.g.edges
  rw [eq]
  exact .add a below hit free c η pin fresh

theorem named_output {s : Sym2 V → Prop} {z : Output.Entry (t+1)} {value : Fin (t+1) → ℚ}
    (eq : p.state = key z.2.2.1) (out : Mapped M ρ td f s z value)
    (ready : Cut.Ready M td f p.state.2.2)
    (rank : ∀ i ∈ boundary M td, value (f i) = ρ i)
    (paired : ∀ a b, s(a,b) ∈ td.introEdges → s(a,b) ∈ M → ρ a = ρ b) :
    ∃ a : Named M ρ td f p.state.2.2, ∀ e, e ∈ a.src.g.edges ↔ s e := by
  obtain ⟨R,mem,D,ψ,weights,pins⟩ := out
  rw [eq] at ready ⊢
  refine ⟨⟨R,D,ψ,weights,?_,paired⟩,mem⟩
  intro i hi
  have act : activity (key z.2.2.1) (f i) = true := ready.hit ⟨i,hi⟩
  rw [key_active] at act
  exact (pins _ act).trans (rank _ hi)

theorem linked_drop {g : V → Fin (t+1)} {z : Output.Entry (t+1)}
    (h : (NiceTD.forgetV u td).SubtreeValid G t) (fit : InjectiveOnBag td.bag g)
    (slots : g = Summary.Bits.Program.restore (td.bag.erase u) f u) (ready : Cut.Ready M td g p.state.2.2)
    (a : Named M ρ td g p.state.2.2) (below : Lineage G t M w ρ td g p a.src.g.edges)
    (pass : Forget.branch p.state.2.2 (g u) = some z)
    (after : Cut.Ready M (.forgetV u td) f (canonical z.2.2.1)) :
    Linked G M w ρ (.forgetV u td) f
      (Bundle.shrink p (Forget.remaining p.state.2.2 (g u)) 0 0 z) := by
  have stay (i) (hi : i ∈ td.bag.erase u) : g i = f i := by
    rw [slots]
    exact if_neg (mem_erase.mp hi).1
  have out := forget_incidence h a.src fit stay p.state.2.2 a.names a.scale a.weights ready pass
  let q := Bundle.shrink p (Forget.remaining p.state.2.2 (g u)) 0 0 z
  have rank (i) (hi : i ∈ boundary M (.forgetV u td)) :
      Cut.scale a.scale (vertexRank p.state.2.2 (f i)) = ρ i := by
    obtain ⟨bag,sat⟩ := mem_inter.mp hi
    rw [← stay _ bag]
    exact a.ranks i (mem_inter.mpr ⟨(mem_erase.mp bag).2,sat⟩)
  obtain ⟨b,mem⟩ := named_output (p := q) rfl out after rank a.paired
  have eq : b.src.g.edges = a.src.g.edges := Finset.ext mem
  refine ⟨b,?_⟩
  rw [eq]
  exact .drop a below slots pass

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.linked_leaf
#print axioms URMForestLift.Reduction.Graph.linked_idle
#print axioms URMForestLift.Reduction.Graph.linked_add
#print axioms URMForestLift.Reduction.Graph.named_output
#print axioms URMForestLift.Reduction.Graph.linked_drop
