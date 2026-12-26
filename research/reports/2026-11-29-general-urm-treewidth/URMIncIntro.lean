import URMIncIntroTrace
import URMIncSource

namespace URMForestLift.Reduction.Numbering
open Finset Summary.Bits
variable {V : Type} {t n : ℕ} {f : V → Fin (t+1)} {B D : Finset V}

/-- Every decoded endpoint keeps its name when the real bag grows.
Only a slot previously read as undefined can acquire a new name. -/
theorem extend_pair (fit : Program.InjectiveOnBag D f) (sub : B ⊆ D)
    (p : Fin n → V) (q : Vertex (t+1) n × Vertex (t+1) n) (r : V × V)
    (inc : Same (q.map (inRow B f p) (inRow B f p)) (r.map some some)) :
    Same (q.map (inRow D f p) (inRow D f p)) (r.map some some) := by
  have child : Program.InjectiveOnBag B f :=
    fun a ha b hb => fit a (sub ha) b (sub hb)
  have keep (a : Vertex (t+1) n) (v : V) (eq : inRow B f p a = some v) :
      inRow D f p a = some v := by
    cases a with
    | inl i =>
      obtain ⟨mem,slot⟩ := (fromBag_iff child i v).mp eq
      exact (fromBag_iff fit i v).mpr ⟨sub mem,slot⟩
    | inr i => exact eq
  rcases inc with e|e
  · obtain ⟨a,b⟩ := Prod.ext_iff.mp e
    exact .inl (Prod.ext (keep q.1 r.1 a) (keep q.2 r.2 b))
  · obtain ⟨a,b⟩ := Prod.ext_iff.mp e
    exact .inr (Prod.ext (keep q.1 r.2 a) (keep q.2 r.1 b))

end URMForestLift.Reduction.Numbering

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n m : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)}
    {ρ : V → ℚ} {u : V}

/-- Inserting a fresh active vertex keeps the entire old forest and
its compression log. The insertion code decodes the old pins and the
new bag rank on a single scale after canonicalization. -/
theorem intro_incidence (h : (NiceTD.introV u td).SubtreeValid G t)
    (L : Source M ρ td) {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag (insert u td.bag) f)
    (x : Row (t+1) n m) (A : RowMap L x f) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment x i))
    (ready : Cut.Ready M td f x) (free : x.1 (f u) = false) (hit : u ∈ satVerts M)
    (c : ↥(Introduce.cells x)) (θ : ℚ ↪o ℚ)
    (pin : ∀ i : Pins x.1 (Fin m), Cut.scale φ (x.2.2.2.2 (token x.1 i)).val =
      Cut.scale θ (c.val (expose x.1 some i)).val)
    (fresh : Cut.scale θ (Introduce.value x (f u) c (.inl (f u))) = ρ u)
    (rank : ∀ v ∈ boundary M td, Cut.scale φ (vertexRank x (f v)) = ρ v) :
    let y := canonical (Introduce.activate x (f u) c)
    ∃ R : Source M ρ (.introV u td), R.g.edges = L.g.edges ∧
      ∃ (D : RowMap R y f) (ψ : ℚ ↪o ℚ),
        (∀ i, (data M ρ).weight (D.name i).val = scaled ψ (segment y i)) ∧
        ∀ v ∈ boundary M (.introV u td), Cut.scale ψ (vertexRank y (f v)) = ρ v := by
  intro y
  let parent := NiceTD.introV u td
  have hu : u ∉ L.g.vertices := by
    rw [L.vertices]
    exact fun a => h.1 (mem_inter.mp a).1
  have active (s : Finset V) : insert u s ∩ satVerts M = insert u (s ∩ satVerts M) := by
    ext v
    by_cases eq : v = u <;> simp [eq,hit]
  have bag : boundary M parent = insert u (boundary M td) := active td.bag
  have vertices : (L.g.withTerminal u).vertices = ground M parent := by
    change insert u L.g.vertices = ground M parent
    rw [L.vertices]
    exact (active td.allVerts).symm
  let R : Source M ρ parent :=
    ⟨L.g.withTerminal u,vertices,L.pairs,L.run,L.safe,L.reduced.withTerminal hu bag⟩
  have same : R.reduced.tree.vertices \ boundary M parent = L.privateSet := by
    change (L.reduced.tree.withTerminal u).vertices \ boundary M parent = L.privateSet
    rw [bag]
    exact Tree.terminal_private (g := L.reduced.tree) (u := u)
      (fun a => hu (L.reduced.trace.vertices_subset a)) (boundary M td)
  have inside : boundary M td ⊆ boundary M parent := by
    rw [bag]
    exact fun _ a => mem_insert_of_mem a
  have inj : Program.InjectiveOnBag (boundary M parent) f :=
    fun a ha b hb => fit a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  let z := Introduce.activate x (f u) c
  let val := Introduce.value x (f u) c
  obtain ⟨β,hβ⟩ := Cut.unpack_scale val θ
  have copied (i : Pins x.1 (Fin m)) :
      Cut.scale β (z.2.2.2.2 (token x.1 i)).val = Cut.scale φ (x.2.2.2.2 (token x.1 i)).val := by
    refine (hβ (token x.1 i)).trans ?_
    rw [pin i]
    unfold val
    rw [Introduce.old_pin _ _ _ free] <;> rfl
  have raw : Displays z β (fromBag (boundary M parent) f)
      R.reduced.tree (boundary M parent) some (data M ρ).weight := by
    unfold Displays
    rw [same]
    refine ⟨A.priv,A.name,?_⟩
    intro i
    refine ⟨extend_pair inj inside (fun j => (A.priv j).val)
      (x.2.2.1 i) (L.reduced.tree.ends (A.name i).val) (A.incidence i),?_⟩
    exact (congrArg (fun r : ℚ => toLex (r,!x.2.2.2.1 i)) (copied (.inr i))).trans (old i).symm
  obtain ⟨ψ,⟨p,e,inc⟩,slots⟩ := raw.canon
  refine ⟨R,rfl,⟨p,e,fun i => (inc i).1⟩,ψ,fun i => (inc i).2.symm,?_⟩
  intro v hv
  obtain ⟨mem,sat⟩ := mem_inter.mp hv
  rcases mem_insert.mp mem with eq|here
  · subst v
    exact (slots (f u) (Introduce.isolated x (f u) c ready.clean free).1).trans
      ((hβ (.inl (f u))).trans fresh)
  · have bit := (ready.active v here).mpr sat
    exact (slots (f v) (by simp [z,Introduce.activate,bit])).trans
      ((copied (.inl ⟨f v,bit⟩)).trans (rank v (mem_inter.mpr ⟨here,sat⟩)))

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Numbering.extend_pair
#print axioms URMForestLift.Reduction.Graph.intro_incidence
