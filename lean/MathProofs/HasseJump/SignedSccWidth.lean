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

private theorem restrict_both {V : Type} [Fintype V] {G H R T : V → V → Prop}
    (first : ∀ a b, H a b → G a b) (second : ∀ a b, T a b → R a b) :
    min (treewidth H) (treewidth T) ≤ min (treewidth G) (treewidth R) ∧
      min (Biclique.side H) (Biclique.side T) ≤ min (Biclique.side G) (Biclique.side R) :=
  ⟨min_le_min (restrict_graph first).1 (restrict_graph second).1,
    min_le_min (restrict_graph first).2 (restrict_graph second).2⟩

theorem improves : width x ≤ Interval.width x ∧ side x ≤ Interval.side x := by
  unfold width side Interval.width Interval.side
  refine restrict_both (V := Fin x.1.code.N) ?_ ?_
  · exact fun a b e => e.imp (fun h => ((cover_iff x a b).mp h).1)
      (fun h => ((cover_iff x b a).mp h).1)
  · exact fun a b e => e.imp (thin_cover x a b) (thin_cover x b a)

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
