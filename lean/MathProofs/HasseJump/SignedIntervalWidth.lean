import MathProofs.HasseJump.SignedIntervalClasses
import MathProofs.HasseJump.SignedIntervalProbe
import MathProofs.HasseJump.BagPairsCover

/-! # One vertex cover per active class

The smallest possible maximum class size is the largest component
of the comparability graph on the active vertices alone. The machine
does not need to compute it, or even the active classes.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram Finset
open Frontier.Exact
open Targets (Source)

variable (x : Source)

def members (f : Fin x.1.code.N → ℕ) (c : ℕ) :=
  univ.filter fun i : Fin x.1.code.N => incident x i.val = true ∧ f i = c

def Bounded (k : ℕ) : Prop := ∃ f, Aligned x f ∧ ∀ c, (members x f c).card ≤ k

noncomputable def cluster := sInf {k | Bounded x k}

theorem bounded_all : Bounded x (amount x) := by
  classical
  refine ⟨fun _ => 0,fun _ _ _ _ _ => rfl,fun c => ?_⟩
  rw [amount_eq]
  exact card_le_card fun i m => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp m).2.1⟩

theorem cluster_le {k : ℕ} (h : Bounded x k) : cluster x ≤ k :=
  Nat.sInf_le (s := {j | Bounded x j}) h

theorem cluster_spec : Bounded x (cluster x) :=
  csInf_mem (s := {j | Bounded x j}) ⟨_,bounded_all x⟩

theorem cover_le_cluster : Pairs.coverNumber (thin x) ≤ cluster x := by
  obtain ⟨f,ok,small⟩ := cluster_spec x
  refine Pairs.cover_le (thin x) fun d => ?_
  obtain ⟨c,eq⟩ := one_class x f ok d
  refine ⟨members x f c,?_,small c⟩
  intro i mi j e
  have mj : j ∈ Blocks.group (thin x) d := by
    rw [Blocks.mem_group,← Blocks.label_edge (thin x) e]
    exact (Blocks.mem_group _ _ _).mp mi
  have hit : active x i ∨ active x j :=
    e.elim (touched x i j) (fun h => Or.symm (touched x j i h))
  have mem (k : Fin x.1.code.N) (a : active x k) (e : f k = c) : k ∈ members x f c :=
    mem_filter.mpr ⟨mem_univ k,a,e⟩
  exact hit.imp (fun a => mem i a (eq i mi a)) (fun a => mem j a (eq j mj a))

theorem thin_bound : treewidth (HasseAdj (thin x).code.rel) ≤ cluster x :=
  (Pairs.width_le_cover (thin x)).trans (cover_le_cluster x)

theorem width_le : width x ≤ cluster x := (min_le_right _ _).trans (thin_bound x)

theorem endpoints_bound : width x ≤ amount x :=
  (width_le x).trans (cluster_le x (bounded_all x))

end HasseJump.Clique.Active.Interval
