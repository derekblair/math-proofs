import StreamingRoster

namespace SumnerSignedRoster
open SumnerUnrooted SimpleGraph

/-- A witness for one root/mode key names its normalized packed rooted form
and supplies the concrete directed root-preserving relabeling. -/
def DirectedRootReceipt {V : Type*} [Finite V] (T : OrientedTree V) (p : V) (k : Nat) : Prop :=
  ∃ u, decodePacked (Nat.card V) k = some u ∧ normalize u = u ∧
    ∃ e : DirIso T.arcs (syntaxOrientedTree u).arcs, e.e p = root u

theorem syntax_rootKey (u : Forest) :
    rootKey (syntaxOrientedTree u) (root u) = pack (word (normalize u)) := by
  let T := syntaxOrientedTree u
  let A := chosenModel T (root u)
  have F : RootIso (chosenTerm T (root u)) u :=
    ⟨A.vertices.symm, by rw [← chosenRoot T (root u), Equiv.symm_apply_apply], fun x y => by
      simpa only [Equiv.apply_symm_apply] using (A.arc_iff (A.vertices.symm x) (A.vertices.symm y)).symm⟩
  exact (normalized_key_iff_rooted_directed_iso).mpr ⟨F⟩

theorem directedRootReceipt_sound {V : Type*} [Finite V] {T : OrientedTree V} {p : V} {k : Nat}
    (h : DirectedRootReceipt T p k) : rootKey T p = k := by
  obtain ⟨u,hd,hn,e,he⟩ := h
  have hk := (decodePacked_sound hd).2
  rw [(rootKey_eq_iff T (syntaxOrientedTree u) p (root u)).mpr ⟨e,he⟩, syntax_rootKey, hn, hk]

theorem directedRootReceipt_exists {V : Type*} [Finite V] (T : OrientedTree V) (p : V) :
    DirectedRootReceipt T p (rootKey T p) := by
  let t := chosenTerm T p
  let A := chosenModel T p
  obtain ⟨F⟩ := normalize_iso t
  have hc : Nat.card V = order (normalize t) := by
    rw [← vertex_card_eq_order]
    exact Nat.card_congr (A.vertices.trans F.vertices.symm)
  refine ⟨normalize t, hc.symm ▸ decode_order_packed (normalize t), normalize_idempotent t, ?_⟩
  refine ⟨⟨A.vertices.trans F.vertices.symm, ?_⟩, ?_⟩
  · intro x y
    refine (A.arc_iff x y).trans ?_
    simpa only [Equiv.apply_symm_apply] using
      (F.arc_iff (F.vertices.symm (A.vertices x)) (F.vertices.symm (A.vertices y))).symm
  · change F.vertices.symm (A.vertices p) = root (normalize t)
    rw [chosenRoot T p, ← F.at_root, Equiv.symm_apply_apply]

theorem peeledCenters_card_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (tree : G.IsTree) : (peeledCenters G).card ≤ 2 := by
  classical
  letI : Nonempty V := tree.isConnected.nonempty
  have con : (G.induce (↑(Finset.univ : Finset V) : Set V)).Preconnected := by
    rw [Finset.coe_univ]
    exact tree.isConnected.preconnected.induce_of_degree_eq_one (s := Set.univ)
      (fun p h => False.elim (h (Set.mem_univ _)))
  exact (peelUntil_exact G _ Finset.univ tree.IsAcyclic con Finset.univ_nonempty (by simp)).2

/-- One comparison receipt per remaining root and mode suffices. The
cardinality bound is mathematical (and holds for every size), not an
implementation estimate. -/
theorem peeledRootMode_witness_bound {V : Type*} [Fintype V] (T : OrientedTree V) :
    ((Finset.univ : Finset Bool) ×ˢ peeledCenters T.graph).card ≤ 4 := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have := peeledCenters_card_le_two T.tree
  omega

/-- Exact canonical-row validation from streamed local rooted receipts.
No global census is needed for this proof obligation. The peeled center
set must still be determined correctly on the decoded underlying graph. -/
theorem canonicalRow_of_local_peel_witnesses {n k : Nat} {t : Forest}
    (decoded : decodePacked n k = some t)
    (lower : ∀ (b : Bool) (p : Vertex t), p ∈ peeledCenters (syntaxGraph t) →
      ∃ j, k ≤ j ∧ DirectedRootReceipt ((syntaxOrientedTree t).mode b) p j)
    (attains : ∃ (b : Bool) (p : Vertex t), p ∈ peeledCenters (syntaxGraph t) ∧
      DirectedRootReceipt ((syntaxOrientedTree t).mode b) p k) :
    CanonicalRow n k := by
  refine ⟨t,decoded,?_⟩
  let T := syntaxOrientedTree t
  have hex := selectedKey_attains T (fun p => p ∈ peeledCenters T.graph) (peeledCenters_nonempty T.tree)
  obtain ⟨b,p,hp,hmin⟩ := hex
  obtain ⟨j,hkj,hj⟩ := lower b p hp
  have hLower : k ≤ peeledKey T := by
    change k ≤ selectedKey T (fun p => p ∈ peeledCenters T.graph)
    rwa [← hmin, directedRootReceipt_sound hj]
  obtain ⟨c,q,hq,hk⟩ := attains
  exact le_antisymm (Nat.sInf_le ⟨c,q,hq,directedRootReceipt_sound hk⟩) hLower

#print axioms directedRootReceipt_sound
#print axioms directedRootReceipt_exists
#print axioms peeledRootMode_witness_bound
#print axioms canonicalRow_of_local_peel_witnesses
end SumnerSignedRoster
