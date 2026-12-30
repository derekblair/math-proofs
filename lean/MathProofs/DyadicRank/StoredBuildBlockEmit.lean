import MathProofs.DyadicRank.StoredBuildBlockAtom

/-! Compile onto a suffix. Only individual atom tapes are traversed
during relocation. There is no traversal of a completed child tree. -/
namespace DyadicRank.StoredBuild.Block
open Tape (Code)
open Tape.Formula (File slot)
open Tape.Ram (SimpleCode)
open StoredBind (simple_cons)
variable {I : Type} {k : ℕ}

def emitTo (k : ℕ) : Block I → ℕ → Code (File I k) → Code (File I k)
  | .zero, s, t => (slot I k s,.const 0) :: t
  | .atom f g, s, t => move (shift k s) (localCode f g) ++ t
  | .add a b, s, t =>
    let i := slot I k s
    emitTo k a s (emitTo k b (s+1) ((i,.add i (slot I k (s+1))) :: t))
  | .neg a, s, t =>
    let i := slot I k s
    let j := slot I k (s+1)
    emitTo k a s ((j,.const (-1)) :: (i,.mul i j) :: t)

theorem emit_spec (a : Block I) (ha : a.Simple) (s : ℕ)
    (t : Code (File I k)) (ht : SimpleCode t) :
    SimpleCode (emitTo k a s t) ∧ (emitTo k a s t).length = a.cost + t.length := by
  induction a generalizing s t with
  | zero =>
    rw [emitTo,cost,List.length_cons,Nat.add_comm 1]
    exact ⟨simple_cons (slot I k s) (.const 0) (Or.inl rfl) ht,rfl⟩
  | atom f g =>
    obtain ⟨hf,he⟩ := local_spec f g ha
    rw [emitTo,List.length_append]
    refine ⟨(move_simple _ hf).append ht,?_⟩
    rw [move,List.length_map,he]
  | add a b ia ib =>
    rw [Simple] at ha
    let i := slot I k s
    let j := slot I k (s+1)
    obtain ⟨hb,hl⟩ := ib ha.2 (s+1) _ (simple_cons i (.add i j) True.intro ht)
    obtain ⟨hf,he⟩ := ia ha.1 s _ hb
    rw [emitTo,cost]
    refine ⟨hf,he.trans ?_⟩
    rw [hl,List.length_cons]
    omega
  | neg a ih =>
    rw [Simple] at ha
    let i := slot I k s
    let j := slot I k (s+1)
    obtain ⟨hf,he⟩ := ih ha s _ (simple_cons j (.const (-1)) (Or.inr (Or.inr rfl))
      (simple_cons i (.mul i j) True.intro ht))
    rw [emitTo,cost]
    refine ⟨hf,he.trans ?_⟩
    rw [List.length_cons,List.length_cons]
    omega

end DyadicRank.StoredBuild.Block
