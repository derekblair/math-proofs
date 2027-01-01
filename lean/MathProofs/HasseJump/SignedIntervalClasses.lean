import MathProofs.HasseJump.SignedIntervalOrder
import MathProofs.HasseJump.BagBlocksRows

/-! # Active components inside the thinned order

A class assignment need only be constant on comparable active pairs of
the original order. Extend it by choosing an active predecessor of each
nonisolated inactive vertex. Upper endpoints force these choices to agree
along every edge of the thinned diagram.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

variable (x : Source)

def Below (i a : Fin x.1.code.N) := active x a ∧ (a = i ∨ x.1.code.rel a i)

def Above (i b : Fin x.1.code.N) := active x b ∧ (i = b ∨ x.1.code.rel i b)

theorem below_exists (i : Fin x.1.code.N) (h : lower x i.val = true) : ∃ a, Below x i a := by
  rcases Bool.or_eq_true_iff.mp h with hi | m
  · exact ⟨i,hi,.inl rfl⟩
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp m
  let a : Fin x.1.code.N := ⟨v,List.mem_range.mp (List.mem_filter.mp hv).1⟩
  exact ⟨a,(mem_endpoints x a).mp hv,.inr ((edge_iff x a i).mp e)⟩

theorem above_exists (j : Fin x.1.code.N) (h : upper x j.val = true) : ∃ b, Above x j b := by
  rcases Bool.or_eq_true_iff.mp h with hj | m
  · exact ⟨j,hj,.inl rfl⟩
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp m
  let b : Fin x.1.code.N := ⟨v,List.mem_range.mp (List.mem_filter.mp hv).1⟩
  exact ⟨b,(mem_endpoints x b).mp hv,.inr ((edge_iff x j b).mp e)⟩

def Aligned (f : Fin x.1.code.N → ℕ) :=
  ∀ i j, active x i → active x j → x.1.code.rel i j → f i = f j

theorem extend_classes (f : Fin x.1.code.N → ℕ) (ok : Aligned x f) :
    ∃ g : Fin x.1.code.N → ℕ, (∀ a, active x a → g a = f a) ∧
      ∀ i j, (thin x).code.rel i j → g i = g j := by
  classical
  have pick (i : Fin x.1.code.N) : ∃ a, (∃ z, Below x i z) → Below x i a := by
    by_cases h : ∃ z, Below x i z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨i,fun u => (h u).elim⟩
  choose r hr using pick
  have matchUp (i b : Fin x.1.code.N) (lo : ∃ z, Below x i z) (hi : Above x i b) :
      f (r i) = f b := by
    obtain ⟨a,h⟩ := hr i lo
    rcases h with e | l
    · rw [e] at a ⊢
      exact hi.2.elim (congrArg f) (ok i b a hi.1)
    refine ok _ _ a hi.1 ?_
    exact hi.2.elim (fun e => e ▸ l) (x.1.isPoset.trans _ _ _ l)
  refine ⟨fun i => f (r i),fun a m =>
    matchUp a a ⟨a,m,.inl rfl⟩ ⟨m,.inl rfl⟩,?_⟩
  intro i j e
  obtain ⟨⟨ij,lo⟩,hi,_⟩ := (keep_iff x i j).mp e
  obtain ⟨a,ha⟩ := below_exists x i lo
  obtain ⟨b,hb⟩ := above_exists x j hi
  have ax : x.1.code.rel a j :=
    ha.2.elim (fun eq => eq.symm ▸ ij) (fun l => x.1.isPoset.trans a i j l ij)
  have by' : x.1.code.rel i b :=
    hb.2.elim (fun eq => eq ▸ ij) (x.1.isPoset.trans i j b ij)
  exact (matchUp i b ⟨a,ha⟩ ⟨hb.1,.inr by'⟩).trans
    (matchUp j b ⟨a,ha.1,.inr ax⟩ hb).symm

theorem one_class (f : Fin x.1.code.N → ℕ) (ok : Aligned x f) (d : ℕ) :
    ∃ c, ∀ i ∈ Frontier.Exact.Blocks.group (thin x) d, active x i → f i = c := by
  obtain ⟨g,keep,eq⟩ := extend_classes x f ok
  by_cases h : d < x.1.code.N
  · let z : Fin x.1.code.N := ⟨d,h⟩
    refine ⟨g z,fun i m ai => ?_⟩
    have path : Relation.TransGen (fun a b => a = b ∨ HasseAdj (thin x).code.rel a b) i z := by
      apply (Frontier.Exact.Blocks.reached_iff (thin x) i z).mp
      change d ∈ Frontier.Exact.Blocks.reached (thin x) i.val
      rw [← (Frontier.Exact.Blocks.mem_group _ _ _).mp m]
      exact Frontier.Exact.Blocks.label_mem _ _
    refine (keep i ai).symm.trans ?_
    have walk (a b : Fin x.1.code.N)
        (p : Relation.TransGen (fun u v => u = v ∨ HasseAdj (thin x).code.rel u v) a b) :
        g a = g b := by
      have step (u v) (e : u = v ∨ HasseAdj (thin x).code.rel u v) : g u = g v :=
        e.elim (congrArg g) (fun l => l.elim (fun t => eq u v t.1) (fun t => (eq v u t.1).symm))
      induction p with
      | single e => exact step _ _ e
      | tail _ e ih => exact ih.trans (step _ _ e)
    exact walk _ _ path
  refine ⟨0,fun i m _ => ?_⟩
  exact (h (((Frontier.Exact.Blocks.mem_group _ _ _).mp m) ▸
    Frontier.Exact.Blocks.label_lt (thin x) i)).elim

end HasseJump.Clique.Active.Interval
