import MathProofs.DyadicRank.StoredNumberInverse

/-! Relabel an arbitrary tape, including all overwritten destinations.
Conjugation by an equivalence commutes with the single-register
update even when a destination coincides with either operand. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Tape (Gate Code eval run)
open Tape.Ram (SimpleCode)
variable {I R : Type}

def gate (e : I ≃ I) : Gate I → Gate I
  | .const z => .const z
  | .add x y => .add (e x) (e y)
  | .mul x y => .mul (e x) (e y)

def code (e : I ≃ I) (ps : Code I) : Code I :=
  ps.map fun t => (e t.1,gate e t.2)

theorem length (e : I ≃ I) (ps : Code I) : (code e ps).length = ps.length := by
  simp only [code,List.length_map]

theorem simple (e : I ≃ I) {ps : Code I} (hp : SimpleCode ps) :
    SimpleCode (code e ps) := by
  intro t ht
  unfold code at ht
  obtain ⟨⟨j,g⟩,hj,rfl⟩ := List.mem_map.mp ht
  have h := hp (j,g) hj
  cases g <;> exact h

def move (e : I ≃ I) (x : I → R) (i : I) := x (e.symm i)

theorem at_move (e : I ≃ I) (x : I → R) (i : I) : move e x (e i) = x i := by
  rw [move,Equiv.symm_apply_apply]

variable [DecidableEq I] [CommRing R]

theorem store_move (e : I ≃ I) (x : I → R) (j : I) (g : Gate I) :
    Function.update (move e x) (e j) (eval (gate e g) (move e x)) =
      move e (Function.update x j (eval g x)) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [at_move]
  by_cases h : i = j
  · subst i
    rw [Function.update_self,Function.update_self]
    cases g <;> simp only [eval,gate,at_move]
  have hn : e i ≠ e j := fun he => h (e.injective he)
  rw [Function.update_of_ne hn,Function.update_of_ne h,at_move]

theorem run_eq (e : I ≃ I) (ps : Code I) (x : I → R) (i : I) :
    run (code e ps) (move e x) (e i) = run ps x i := by
  induction ps generalizing x with
  | nil => exact at_move e x i
  | cons t ps ih =>
    obtain ⟨j,g⟩ := t
    change run ((e j,gate e g)::code e ps) (move e x) (e i) = run ((j,g)::ps) x i
    rw [run,run,store_move,ih]

end DyadicRank.StoredNumber
