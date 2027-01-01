import URMIncRebase
import URMIncEdge
import URMIncJoin

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

def FitsCode {b n m : ℕ} {I : Type} [Fintype I] (x : Row b n m)
    (φ : ℚ ↪o ℚ) (mask : Fin b → Bool) (j : Fin m → I)
    (c : Code (Pins mask I)) (η : ℚ ↪o ℚ) :=
  ∀ i : Pins mask (Fin m), Cut.scale φ (x.2.2.2.2 (token mask i)).val =
    Cut.scale η (c (expose mask j i)).val

/-- Original support at the root of a concrete derivation. Each step
stores the children's decodings against exactly the supports produced
below them. The two scans also record every decision on original names.
All nodes use the same matching, objective and rational assignment. -/
inductive Lineage (G : SimpleGraph V) (t : ℕ) (M : Finset (Sym2 V))
    (w : Sym2 V → ℤ) (ρ : V → ℚ) :
    NiceTD V → (V → Fin (t+1)) → Bundle (t+1) → Finset (Sym2 V) → Prop
  | leaf (f : V → Fin (t+1)) : Lineage G t M w ρ .leaf f (Bundle.start _) ∅
  | idle {td : NiceTD V} {f : V → Fin (t+1)} {p : Bundle (t+1)} {u : V}
      (a : Named M ρ td f p.state.2.2)
      (below : Lineage G t M w ρ td f p a.src.g.edges)
      (miss : u ∉ satVerts M) (free : p.state.2.2.1 (f u) = false) :
      Lineage G t M w ρ (.introV u td) f p a.src.g.edges
  | add {td : NiceTD V} {f : V → Fin (t+1)} {p : Bundle (t+1)} {u : V}
      (a : Named M ρ td f p.state.2.2)
      (below : Lineage G t M w ρ td f p a.src.g.edges)
      (hit : u ∈ satVerts M) (free : p.state.2.2.1 (f u) = false)
      (c : ↥(Introduce.cells p.state.2.2)) (η : ℚ ↪o ℚ)
      (pin : FitsCode p.state.2.2 a.scale p.state.2.2.1 some c.val η)
      (fresh : Cut.scale η (Introduce.value p.state.2.2 (f u) c (.inl (f u))) = ρ u) :
      Lineage G t M w ρ (.introV u td) f (Bundle.activate (f u) p c) a.src.g.edges
  | drop {td : NiceTD V} {f g : V → Fin (t+1)} {p : Bundle (t+1)} {u : V}
      {z : Output.Entry (t+1)} (a : Named M ρ td g p.state.2.2)
      (below : Lineage G t M w ρ td g p a.src.g.edges)
      (slots : g = Summary.Bits.Program.restore (td.bag.erase u) f u)
      (pass : Forget.branch p.state.2.2 (g u) = some z) :
      Lineage G t M w ρ (.forgetV u td) f
        (Bundle.shrink p (Forget.remaining p.state.2.2 (g u)) 0 0 z) a.src.g.edges
  | skip {td : NiceTD V} {f : V → Fin (t+1)} {p q : Bundle (t+1)} {u v : V}
      (a : Named M ρ td f p.state.2.2)
      (below : Lineage G t M w ρ td f p a.src.g.edges)
      (off : ¬ Edge.Active p.state.2.2 (f u) (f v))
      (step : q ∈ Bundle.insertEdge (f u) (f v) (flag M s(u,v)) (flag M s(u,v)) (w s(u,v)) p) :
      Lineage G t M w ρ (.introE u v td) f q a.src.g.edges
  | edge {td : NiceTD V} {f : V → Fin (t+1)} {p q : Bundle (t+1)} {u v : V}
      {z : Output.Entry (t+1)} {H : Finset (Sym2 V)} (a : Named M ρ td f p.state.2.2)
      (below : Lineage G t M w ρ td f p a.src.g.edges)
      (h : (NiceTD.introE u v td).SubtreeValid G t)
      (act : Edge.Active p.state.2.2 (f u) (f v))
      (step : q ∈ Bundle.insertEdge (f u) (f v) (flag M s(u,v)) (flag M s(u,v)) (w s(u,v)) p)
      (pass : Edge.branch p.state.2.2 (f u) (f v) (flag M s(u,v)) = some z)
      (out : q.state = key z.2.2.1) (bits : Sym2 V → Prop)
      (copy : ∀ i, bits (edgeEnum h a.src a.names.name i).val ↔
        decision (Edge.pairs p.state.2.2 (f u) (f v))
          (Edge.scores p.state.2.2 (f u) (f v) (flag M s(u,v))) i)
      (play : Replays a.src.g a.src.reduced.tree (inputsAt M td) bits (fun e => e ∈ H))
      (fresh : s(u,v) ∈ H ↔ bits s(u,v)) :
      Lineage G t M w ρ (.introE u v td) f q H
  | join {l r : NiceTD V} {f : V → Fin (t+1)} {p q : Bundle (t+1)}
      {z : Output.Entry (t+1)} {H : Finset (Sym2 V)}
      (a : Named M ρ l f p.state.2.2) (d : Named M ρ r f q.state.2.2)
      (left : Lineage G t M w ρ l f p a.src.g.edges)
      (right : Lineage G t M w ρ r f q d.src.g.edges)
      (h : (NiceTD.join l r).SubtreeValid G t)
      (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2)) (η : ℚ ↪o ℚ)
      (lpin : FitsCode p.state.2.2 a.scale p.state.2.2.1 Sum.inl c.val η)
      (rpin : FitsCode q.state.2.2 d.scale p.state.2.2.1 Sum.inr c.val η)
      (pass : RowJoin.combine p.state.2.2 q.state.2.2 c = some z)
      (bits : Sym2 V → Prop)
      (copy : ∀ i, bits (joinEnum h a.src d.src a.names.name d.names.name i).val ↔
        decision (RowJoin.ends p.state.2.2 q.state.2.2) (RowJoin.weights p.state.2.2 q.state.2.2 c) i)
      (playL : Replays a.src.g a.src.reduced.tree (inputsAt M l) bits (fun e => e ∈ H))
      (playR : Replays d.src.g d.src.reduced.tree (inputsAt M r) bits (fun e => e ∈ H)) :
      Lineage G t M w ρ (.join l r) f (Bundle.combine p q c z) H

def Linked (G : SimpleGraph V) (M : Finset (Sym2 V)) (w : Sym2 V → ℤ)
    (ρ : V → ℚ) (td : NiceTD V) (f : V → Fin (t+1)) (p : Bundle (t+1)) :=
  ∃ a : Named (t := t) M ρ td f p.state.2.2, Lineage G t M w ρ td f p a.src.g.edges

variable {H : Finset (Sym2 V)}

theorem FitsCode.shift {b n m : ℕ} {I : Type} [Fintype I] {x : Row b n m}
    {φ η : ℚ ↪o ℚ} {mask : Fin b → Bool} {j : Fin m → I} {c : Code (Pins mask I)}
    (a : FitsCode x φ mask j c η) (θ : ℚ ↪o ℚ) :
    FitsCode x (φ.trans θ) mask j c (η.trans θ) :=
  fun i => congrArg θ (a i)

/-- Change coordinates throughout a derivation without changing a
single occurrence decision or the support supplied to the next step. -/
theorem Lineage.rebase (tree : Lineage G t M w ρ td f p H)
    (h : td.SubtreeValid G t) (θ : ℚ ↪o ℚ)
    (eq : ∀ i ∈ ground M td, θ (ρ i) = σ i) :
    Lineage G t M w σ td f p H := by
  induction tree with
  | leaf => exact .leaf _
  | @idle td f p u a _ miss free ih =>
    have sub (i) (hi : i ∈ ground M td) := eq i (Cut.intro_ground M u td hi)
    exact .idle (a.rebase h.2.2 θ sub) (ih h.2.2 sub) miss free
  | @add td f p u a _ hit free c η pin fresh ih =>
    have sub (i) (hi : i ∈ ground M td) := eq i (Cut.intro_ground M u td hi)
    exact .add (a.rebase h.2.2 θ sub) (ih h.2.2 sub) hit free c (η.trans θ)
      (pin.shift θ) ((congrArg θ fresh).trans (eq u (mem_inter.mpr ⟨mem_insert_self _ _,hit⟩)))
  | drop a _ slots pass ih =>
    exact .drop (a.rebase h.2 θ eq) (ih h.2 eq) slots pass
  | skip a _ off step ih =>
    exact .skip (a.rebase h.2.2.2.2 θ eq) (ih h.2.2.2.2 eq) off step
  | edge a _ valid act step pass out bits copy play fresh ih =>
    exact .edge (a.rebase h.2.2.2.2 θ eq) (ih h.2.2.2.2 eq) valid act step pass out
      bits copy play fresh
  | @join l r f p q z H a d _ _ valid c η lpin rpin pass bits copy pl pr il ir =>
    have L (i) (hi : i ∈ ground M l) := eq i (mem_inter.mpr
      ⟨mem_union_left _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    have R (i) (hi : i ∈ ground M r) := eq i (mem_inter.mpr
      ⟨mem_union_right _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    exact .join (a.rebase h.2.2.2.1 θ L) (d.rebase h.2.2.2.2 θ R)
      (il h.2.2.2.1 L) (ir h.2.2.2.2 R) valid c (η.trans θ)
      (lpin.shift θ) (rpin.shift θ) pass bits copy pl pr

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.FitsCode.shift
#print axioms URMForestLift.Reduction.Graph.Lineage.rebase
