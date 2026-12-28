import MathProofs.HasseJump.SignedSccThin
import MathProofs.HasseJump.SignedSccTime
import MathProofs.HasseJump.SignedIntervalSide
import MathProofs.HasseJump.Relabel

/-! # Both separator parameters improve weakly

Each probe uses a spanning subgraph of the corresponding earlier graph.
An alternative bound counts only active vertices in one strong component.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram Finset
open Targets (Source)

noncomputable def side (x : Source) := Interval.side (cut x)

private theorem restrict_graph {V : Type} [Fintype V] {G H : V → V → Prop}
    (sub : ∀ a b, H a b → G a b) :
    treewidth H ≤ treewidth G ∧ Biclique.side H ≤ Biclique.side G := by
  refine ⟨Nat.sInf_le (s := {t | TreewidthLE H t})
    (treewidthLE_comap (Equiv.refl V) sub (treewidth_attained G)),?_⟩
  apply (Biclique.thin_iff _ _).mp
  intro A B dis large edges
  exact (Biclique.side_spec G).1 A B dis large fun a ha b hb => sub a b (edges a ha b hb)

variable (x : Source)

theorem improves : width x ≤ Interval.width x ∧ side x ≤ Interval.side x := by
  have first := restrict_graph (G := HasseAdj x.1.code.rel) (H := HasseAdj (order x).code.rel)
    (fun a b e => e.imp (fun h => ((cover_iff x a b).mp h).1)
      (fun h => ((cover_iff x b a).mp h).1))
  have second := restrict_graph (G := HasseAdj (Interval.thin x).code.rel)
    (H := HasseAdj (Interval.thin (cut x)).code.rel)
    (fun a b e => e.imp (thin_cover x a b) (thin_cover x b a))
  exact ⟨min_le_min first.1 second.1,min_le_min first.2 second.2⟩

def population := (univ : Finset (Fin x.1.code.N)).sup fun a =>
  (Interval.members x (fun i => label x i.val) (label x a.val)).card

theorem population_le : population x ≤ amount x := by
  classical
  rw [amount_eq]
  refine Finset.sup_le fun a _ => card_le_card ?_
  intro i m
  exact mem_filter.mpr ⟨mem_univ i,(mem_filter.mp m).2.1⟩

theorem cluster_le : Interval.cluster (cut x) ≤ population x := by
  refine Interval.cluster_le _ ⟨fun i => label x i.val,?_,?_⟩
  · exact fun a b _ _ h => ((rel_iff x a b).mp h).2
  · intro c
    let s := Interval.members (cut x) (fun i => label x i.val) c
    by_cases live : s.Nonempty
    · obtain ⟨a,ha⟩ := live
      have eq : label x a.val = c := (mem_filter.mp ha).2.2
      refine le_trans ?_ (Finset.le_sup (f := fun v : Fin x.1.code.N =>
        (Interval.members x (fun i => label x i.val) (label x v.val)).card) (mem_univ a))
      apply card_le_card
      intro i hi
      obtain ⟨_,ai,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ i,(active_iff_cut x i).mp ai,e.trans eq.symm⟩
    · change s.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp live,card_empty]
      exact Nat.zero_le _

theorem population_bound : width x ≤ population x :=
  (Interval.width_le (cut x)).trans (cluster_le x)

end HasseJump.Clique.Active.Scc
