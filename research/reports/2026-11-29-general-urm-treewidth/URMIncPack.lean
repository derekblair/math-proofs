import URMIncNames
import URMCutPack

namespace URMForestLift.Reduction.Incidence
open Finset Summary.Bits Numbering
variable {U V Y E I : Type} [LinearOrder Y] {b n m : ℕ}
    {h : Tree I Y} {A : Finset Y} {k : Y → U} {z : I → Cut.Score}
    {ports : Fin b → U} {x : Row b n m} {φ : ℚ ↪o ℚ}

def decodeAt (ports : Fin b → U) (k : Y → U) {D : Finset Y} (p : Fin n ≃ ↥D) :
    Vertex b n → U := Sum.elim ports (fun i => k (p i).val)

/-- Read a numbered row against a tree in a second naming system.
The bag map is fixed. Only private and edge slots can be permuted. -/
def Displays (x : Row b n m) (φ : ℚ ↪o ℚ) (ports : Fin b → U)
    (h : Tree I Y) (A : Finset Y) (k : Y → U) (z : I → Cut.Score) :=
  ∃ (p : Fin n ≃ ↥(h.vertices \ A)) (e : Fin m ≃ ↥h.edges),
    ∀ i, Same ((x.2.2.1 i).map (decodeAt ports k p) (decodeAt ports k p))
      ((h.ends (e i).val).map k k) ∧ scaled φ (segment x i) = z (e i).val

theorem Displays.canon (a : Displays x φ ports h A k z) :
    ∃ ψ, Displays (canonical x) ψ ports h A k z ∧
      ∀ i, x.1 i = true → Cut.scale ψ (vertexRank (canonical x) i) =
        Cut.scale φ (vertexRank x i) := by
  obtain ⟨ψ,rank,_,u,v,ends,score⟩ := Cut.canonical_maps x φ
  obtain ⟨p,e,hit⟩ := a
  let r := u.symm.trans p
  let read := decodeAt ports k r
  have eq (t : Vertex b n) : read (t.map id u) = decodeAt ports k p t := by
    cases t with
    | inl i => rfl
    | inr i => simp [read,decodeAt,r]
  refine ⟨ψ,⟨r,v.symm.trans e,?_⟩,rank⟩
  intro j
  obtain ⟨i,rfl⟩ := v.surjective j
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  refine ⟨?_,(score i).trans (hit i).2⟩
  have mapped := map_same (reverse_same (ends i)) read
  have pair (a : Vertex b n × Vertex b n) :
      (a.map (Sum.map id u) (Sum.map id u)).map read read =
        a.map (decodeAt ports k p) (decodeAt ports k p) :=
    Prod.ext (eq a.1) (eq a.2)
  rw [pair] at mapped
  exact chain_same mapped (hit i).1

variable [LinearOrder V] [LinearOrder E] {g : Tree E V} {f : V → U}
    {w : E → ℕ ×ₗ Bool} {D : Finset V}

theorem display_row (T : Finset V) (d : V → Bool) (u : V → ℕ) (φ : ℚ ↪o ℚ)
    (inj : Function.Injective f) (inj' : Function.Injective k)
    (vs : names g f = names h k) (es : whole g (scaled φ ∘ w) f = whole h z k)
    (slots : ∀ v y, f v = k y → (v ∈ D ↔ y ∈ A)) :
    ∃ ψ, Displays (Output.row D T g d u w) ψ (f ∘ D.orderEmbOfFin rfl) h A k z ∧
      ∀ i, Cut.scale ψ (vertexRank (Output.row D T g d u w) i) =
        Cut.scale φ (u (D.orderEmbOfFin rfl i)) := by
  obtain ⟨p,pv⟩ := private_names inj inj' vs slots
  obtain ⟨e,ev⟩ := edge_names inj inj' es
  let priv := ((g.vertices \ D).orderIsoOfFin rfl).toEquiv.trans p
  let edges := (g.edges.orderIsoOfFin rfl).toEquiv.trans e
  let read := decodeAt (f ∘ D.orderEmbOfFin rfl) k priv
  have eq (a : Vertex D.card (g.vertices \ D).card) : read a = f (Output.unpack D g a) := by
    cases a with
    | inl i => rfl
    | inr i => exact (pv ((g.vertices \ D).orderIsoOfFin rfl i)).symm
  let r := Output.ranks D g u w
  obtain ⟨ψ,pin⟩ := Cut.unpack_scale r φ
  refine ⟨ψ,⟨priv,edges,?_⟩,fun i => pin (.inl i)⟩
  intro i
  have hit := ev (g.edges.orderIsoOfFin rfl i)
  constructor
  · have same (a : Vertex D.card (g.vertices \ D).card × Vertex D.card (g.vertices \ D).card) :
        a.map read read = (a.map (Output.unpack D g) (Output.unpack D g)).map f f :=
      Prod.ext (eq a.1) (eq a.2)
    change Same ((Output.endpoints D g i).map read read) _
    rw [same,Output.endpoints_spec]
    exact hit.1
  · refine Eq.trans ?_ hit.2
    let j := g.edges.orderEmbOfFin rfl i
    change toLex (ψ ((indexRank r (.inr i)).val : ℚ),!(!(ofLex (w j)).2)) =
      toLex (Cut.scale φ (r (.inr i)),(ofLex (w j)).2)
    rw [pin,Bool.not_not]

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.Displays.canon
#print axioms URMForestLift.Reduction.Incidence.display_row
