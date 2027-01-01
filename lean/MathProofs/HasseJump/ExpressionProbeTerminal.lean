import MathProofs.HasseJump.ExpressionProbeBalance
import MathProofs.HasseJump.ExpressionProbeWitness

/-! # Local task on two disjoint sets of terminals

A query prescribes which terminals lie inside a global cut. The cost
promise compares the sizes of the two test sets with *row counts*
of competing cuts. This is weaker than minimizing the number of tests.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

structure Answer (V : Type) where
  side : Finset V
  near : Finset V
  far : Finset V

abbrev Oracle (V : Type) := Finset V → Finset V → Answer V

variable {V : Type} [DecidableEq V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G]

def Answer.price (a : Answer V) := max a.near.card a.far.card

def Sound (a : Answer V) :=
  Tests G a.side a.near ∧ Tests G (univ \ a.side) a.far

def Separates (ask : Oracle V) :=
  ∀ T W, W ⊆ T →
    T ∩ (ask T W).side = W ∧ Sound G (ask T W) ∧
    ∀ A, T ∩ A = W → (ask T W).price ≤ load G A

/-- A finite implementation exists without any efficiency hypothesis.
This proof minimizes over all vertex sets, not just terminal splits. -/
theorem exists_oracle : ∃ ask : Oracle V, Separates G ask := by
  classical
  have each (T W : Finset V) : ∃ a : Answer V, W ⊆ T →
      T ∩ a.side = W ∧ Sound G a ∧ ∀ A, T ∩ A = W → a.price ≤ load G A := by
    by_cases sub : W ⊆ T
    · let options := (univ : Finset (Finset V)).filter fun A => T ∩ A = W
      have hit : W ∈ options := mem_filter.mpr ⟨mem_univ _,inter_eq_right.mpr sub⟩
      obtain ⟨A,ha,minimal⟩ := exists_min_image options (load G) ⟨W,hit⟩
      obtain ⟨⟨U,u,a⟩,⟨L,l,b⟩⟩ := witnesses G A
      exact ⟨⟨A,U,L⟩,fun _ => ⟨(mem_filter.mp ha).2,⟨u,l⟩,fun B e =>
        (max_le a b).trans (minimal B (mem_filter.mpr ⟨mem_univ _,e⟩))⟩⟩
    · exact ⟨⟨∅,∅,∅⟩,fun h => (sub h).elim⟩
  choose ask ok using each
  exact ⟨ask,ok⟩

/-- A lower certificate is also enough. The witness of small load
may differ from the returned cut. -/
theorem certified {ask : Oracle V} (rank : Finset V → ℕ)
    (upper : ∀ A, rank A ≤ load G A)
    (ok : ∀ T W, W ⊆ T →
      T ∩ (ask T W).side = W ∧ Sound G (ask T W) ∧
      (ask T W).price ≤ rank (ask T W).side ∧
      ∀ A, T ∩ A = W → rank (ask T W).side ≤ rank A) :
    Separates G ask := by
  intro T W sub
  obtain ⟨side,sound,le,low⟩ := ok T W sub
  exact ⟨side,sound,fun A e => le.trans ((low A e).trans (upper A))⟩

end HasseJump.Clique.Search.Probe
