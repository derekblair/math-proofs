import MathProofs.HasseJump.SlotTables

/-! # Exact number of nodes after adding private leaves

Each old leaf occurs once on a valid presentation. At a fork this
makes the two sets of private leaves disjoint as well.
-/
namespace HasseJump.Clique.Slots
open Finset
open scoped Classical
noncomputable section

variable {V W K : Type} [DecidableEq V] [Fintype W]

private def overSet (owner : W → V × Bool) (A : Finset V) : Finset W :=
  univ.filter fun w => (owner w).1 ∈ A

private theorem over_union (owner : W → V × Bool) {A B : Finset V}
    (sep : ∀ x ∈ A, x ∉ B) :
    (overSet owner (A ∪ B)).card = (overSet owner A).card + (overSet owner B).card := by
  have split : overSet owner (A ∪ B) = overSet owner A ∪ overSet owner B := by
    ext w
    simp [overSet]
  rw [split]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun w a b => sep _ (mem_filter.mp a).2 (mem_filter.mp b).2

private theorem probe_subtree (owner : W → V × Bool) (t : Term V K) (ok : t.Valid) :
    (probe owner t).nodes = t.nodes + 4*(overSet owner t.verts).card := by
  unfold probe
  induction t with
  | empty i => simp [decorate,Term.nodes,Term.verts,overSet]
  | leaf x i =>
    have nd := (probeLeaves_perm owner).nodup_iff.mpr (nodup_toList _)
    have eq : ((probeLeaves owner).filter fun w => decide ((owner w).1 = x)).toFinset =
        overSet owner {x} := by
      ext w
      simp [overSet,(probeLeaves_perm owner).mem_iff]
    rw [decorate,star_nodes,Term.nodes,Term.verts,← eq,List.toFinset_card_of_nodup (nd.filter _)]
  | fork l r il ir =>
    rw [decorate,Term.nodes,Term.nodes,Term.verts,over_union owner ok.2.2,il ok.1,ir ok.2.1]
    omega
  | paint i j t ih =>
    rw [decorate,Term.nodes,Term.nodes,Term.verts,ih ok]
    omega
  | link i j t ih =>
    rw [decorate,Term.nodes,Term.nodes,Term.verts,ih ok.1]
    omega

theorem probe_nodes [DecidableEq K] (owner : W → V × Bool) {t : Term V K}
    {G : V → V → Prop} (pres : t.Presents true G) :
    (probe owner t).nodes = t.nodes + 4*Fintype.card W := by
  have full : overSet owner t.verts = univ := by
    ext w
    simp [overSet,pres.2.1]
  rw [probe_subtree owner t pres.1,full,card_univ]

end
end HasseJump.Clique.Slots
