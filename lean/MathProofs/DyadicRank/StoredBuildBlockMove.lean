import MathProofs.DyadicRank.StoredBuildBlock

/-! An injection of register files suffices. A relocated tape
respects the restricted input, and leaves all exterior slots intact. -/
namespace DyadicRank.StoredBuild.Block
open Tape (Code Gate run)
open Tape.Ram (SimpleCode)
variable {I J R : Type}

def moveGate (f : I → J) : Gate I → Gate J
  | .const z => .const z
  | .add i j => .add (f i) (f j)
  | .mul i j => .mul (f i) (f j)

def move (f : I → J) (ps : Code I) : Code J :=
  ps.map fun t => (f t.1,moveGate f t.2)

theorem move_simple (f : I → J) {ps : Code I} (hp : SimpleCode ps) :
    SimpleCode (move f ps) := by
  intro t ht
  unfold move at ht
  obtain ⟨⟨i,g⟩,hi,rfl⟩ := List.mem_map.mp ht
  have h := hp (i,g) hi
  cases g <;> exact h

variable [DecidableEq J] [CommRing R]

theorem outside (f : I → J) (ps : Code I) (x : J → R) (j : J)
    (hj : ∀ i, j ≠ f i) : run (move f ps) x j = x j := by
  induction ps generalizing x with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨i,g⟩ := t
    change run ((f i,moveGate f g)::move f ps) x j = _
    rw [run,ih,Function.update_of_ne (hj i)]

theorem restrict_store [DecidableEq I] {f : I → J} (hf : Function.Injective f)
    (x : J → R) (i : I) (g : Gate I) :
    Function.update x (f i) (Tape.eval (moveGate f g) x) ∘ f =
      Function.update (x ∘ f) i (Tape.eval g (x ∘ f)) := by
  funext a
  rw [Function.comp_apply]
  by_cases ha : a = i
  · subst a
    rw [Function.update_self,Function.update_self]
    cases g <;> rfl
  have h : f a ≠ f i := fun e => ha (hf e)
  rw [Function.update_of_ne h,Function.update_of_ne ha,Function.comp_apply]

theorem run_move [DecidableEq I] {f : I → J} (hf : Function.Injective f)
    (ps : Code I) (x : J → R) (i : I) :
    run (move f ps) x (f i) = run ps (x ∘ f) i := by
  induction ps generalizing x with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨j,g⟩ := t
    change run ((f j,moveGate f g)::move f ps) x (f i) = _
    rw [run,ih,restrict_store hf,run]

end DyadicRank.StoredBuild.Block
