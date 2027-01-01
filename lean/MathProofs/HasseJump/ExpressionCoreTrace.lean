import MathProofs.HasseJump.ExpressionProbeMachine
import MathProofs.HasseJump.ExpressionProbeStack

/-! # Completing partial sides of a cut

A trace prescribes membership only on a terminal set. A surviving
partial assignment must extend to a full side of rank at most j.
The terminal minimum tests this before the next branching step.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Cuts.Numeric (Masks code inside takeOut)
open Probe (cutRank)
open Probe.Numeric (merge_eq singleton_code atMost)
open Profiles (target)

abbrev Hint := List ℕ × List ℕ
abbrev State := List ℕ × Masks

def add (n : ℕ) (w : List ℕ) (x : ℕ) := Probe.Numeric.merge n w [x]

def test (p : Poset) (j : ℕ) (t w : List ℕ) :=
  atMost Probe.Table.minimum ((p,t,w),j)

def seed (p : Poset) (j : ℕ) (h : Hint) : State :=
  (h.1,[h.2].filter (test p j h.1))

def branch (p : Poset) (j : ℕ) (s : State) (x : ℕ) : Masks :=
  let t := add p.code.N s.1 x
  let rows := s.2 ++ s.2.map fun w => add p.code.N w x
  (rows.filter (test p j t)).dedup

/-- Overflow empties the list permanently. -/
def step (p : Poset) (j b : ℕ) (s : State) (x : ℕ) : State :=
  let rows := branch p j s x
  (add p.code.N s.1 x, bif decide (rows.length ≤ b) then rows else [])

def enumerate (p : Poset) (j b : ℕ) (h : Hint) : Masks :=
  ((takeOut (List.range p.code.N) h.1).foldl (step p j b) (seed p j h)).2

variable {p : Poset} {j b : ℕ} {T W U A : Finset (Fin p.code.N)}
  {L : Masks} {x : Fin p.code.N}

noncomputable def sides (p : Poset) (j : ℕ) (T W : Finset (Fin p.code.N)) : Finset (Finset (Fin p.code.N)) := by
  classical
  exact univ.filter fun A => T ∩ A = W ∧ cutRank (target false p) A ≤ j

theorem mem_sides :
    A ∈ sides p j T W ↔ T ∩ A = W ∧ cutRank (target false p) A ≤ j := by
  classical
  simp [sides]

def Exact (p : Poset) (j : ℕ) (T W U : Finset (Fin p.code.N)) (L : Masks) :=
  L.Nodup ∧ ∀ w, w ∈ L ↔ ∃ A ∈ sides p j T W, w = code (U ∩ A)

theorem test_iff (sub : W ⊆ T) :
    test p j (code T) (code W) = true ↔ ∃ A ∈ sides p j T W, True := by
  simp only [test,Probe.Numeric.atMost_spec Probe.Table.minimum_spec p T W sub j,
    mem_sides,and_true]

theorem initial (sub : W ⊆ T) : Exact p j T W T (seed p j (code T,code W)).2 := by
  refine ⟨(List.nodup_singleton _).filter _,fun w => ?_⟩
  simp only [seed,List.mem_filter,List.mem_singleton]
  constructor
  · rintro ⟨rfl,yes⟩
    obtain ⟨A,m,_⟩ := (test_iff sub).mp yes
    exact ⟨A,m,congrArg code (mem_sides.mp m).1.symm⟩
  · rintro ⟨A,m,rfl⟩
    rw [(mem_sides.mp m).1]
    exact ⟨rfl,(test_iff sub).mpr ⟨A,m,trivial⟩⟩

theorem add_eq {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    add n (code S) v.val = code (insert v S) := by
  rw [add,← singleton_code,merge_eq,union_comm,singleton_union]

private theorem pass {V D : Finset (Fin p.code.N)} (sub : T ⊆ V)
    (small : D ⊆ V) (e : T ∩ D = W)
    (yes : test p j (code V) (code D) = true) :
    ∃ A ∈ sides p j T W, code D = code (V ∩ A) := by
  obtain ⟨A,m,_⟩ := (test_iff small).mp yes
  obtain ⟨eq,r⟩ := mem_sides.mp m
  refine ⟨A,mem_sides.mpr ⟨?_,r⟩,congrArg code eq.symm⟩
  rw [← e,← eq,← inter_assoc,inter_eq_left.mpr sub]

theorem advance_exact (sub : T ⊆ U) (fresh : x ∉ U) (h : Exact p j T W U L) :
    Exact p j T W (insert x U) (branch p j (code U,L) x.val) := by
  refine ⟨List.nodup_dedup _,fun w => ?_⟩
  simp only [branch,List.mem_dedup,List.mem_filter,List.mem_append,List.mem_map,add_eq]
  constructor
  · rintro ⟨old | ⟨v,mv,rfl⟩,yes⟩
    · obtain ⟨A,m,rfl⟩ := (h.2 w).mp old
      apply pass (sub.trans (subset_insert _ _))
        (inter_subset_left.trans (subset_insert _ _)) _ yes
      rw [← inter_assoc,inter_eq_left.mpr sub,(mem_sides.mp m).1]
    · obtain ⟨A,m,rfl⟩ := (h.2 v).mp mv
      rw [add_eq] at yes ⊢
      apply pass (sub.trans (subset_insert _ _))
        (insert_subset_insert x inter_subset_left) _ yes
      rw [← (mem_sides.mp m).1]
      ext y
      simp only [mem_inter,mem_insert]
      exact ⟨fun z => ⟨z.1,z.2.elim (fun e => (fresh (e ▸ sub z.1)).elim) And.right⟩,
        fun z => ⟨z.1,.inr ⟨sub z.1,z.2⟩⟩⟩
  · rintro ⟨A,m,rfl⟩
    have old := (h.2 _).mpr ⟨A,m,rfl⟩
    refine ⟨?_,(test_iff inter_subset_left).mpr
      ⟨A,mem_sides.mpr ⟨rfl,(mem_sides.mp m).2⟩,trivial⟩⟩
    by_cases hx : x ∈ A
    · refine .inr ⟨_,old,?_⟩
      rw [add_eq]
      apply congrArg code
      ext y
      simp only [mem_insert,mem_inter]
      exact ⟨fun z => z.elim (fun e => ⟨.inl e,e.symm ▸ hx⟩) (fun z => ⟨.inr z.1,z.2⟩),
        fun z => z.1.imp_right fun hy => ⟨hy,z.2⟩⟩
    · left
      have eq : insert x U ∩ A = U ∩ A := by
        ext y
        simp only [mem_inter,mem_insert]
        exact ⟨fun z => ⟨z.1.resolve_left (fun e => hx (e ▸ z.2)),z.2⟩,
          fun z => ⟨.inr z.1,z.2⟩⟩
      rwa [eq]

end HasseJump.Clique.Search.Cores.Traces
