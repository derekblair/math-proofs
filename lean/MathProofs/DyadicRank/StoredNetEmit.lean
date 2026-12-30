import MathProofs.DyadicRank.StoredNetBoth

/-! A binary operation uses the adjacent temporary after evaluating
its left operand. The two source addresses need not be different. -/
namespace DyadicRank.StoredNet
open Tape (Formula Code Gate)
open Tape.Formula (File slot size)
open Tape.Ram (Simple SimpleFormula)
open StoredBind (simple_cons)
variable {I J : Type} {k : ℕ}

def write (f : I → File J k) : Formula I → ℕ → Code (File J k) → Code (File J k)
  | .lit z, s, u => (slot J k s,.const z) :: u
  | .leaf i, s, u =>
    let j := slot J k s
    (j,.const 1) :: (j,.mul j (f i)) :: u
  | .node m a b, s, u =>
    let i := slot J k s
    let j := slot J k (s+1)
    let g := if m then Gate.mul i j else Gate.add i j
    write f a s (write f b (s+1) ((i,g) :: u))

theorem write_size (f : I → File J k) (a : Formula I) (ha : SimpleFormula a) (s : ℕ) :
    Sized (write f a s) a.size := by
  induction a generalizing s with
  | lit z =>
    intro u hu
    rw [write,size,List.length_cons,Nat.add_comm 1]
    exact ⟨simple_cons (slot J k s) (.const z) ha hu,rfl⟩
  | leaf i =>
    intro u hu
    rw [write,size,List.length_cons,List.length_cons,Nat.add_comm 2]
    let j := slot J k s
    exact ⟨simple_cons j (.const 1) (Or.inr (Or.inl rfl))
      (simple_cons j (.mul j (f i)) True.intro hu),rfl⟩
  | node m a b ia ib =>
    let i := slot J k s
    let j := slot J k (s+1)
    let g := if m then Gate.mul i j else Gate.add i j
    have hg : Simple g := by unfold g; cases m <;> exact True.intro
    have ht : Sized (fun u => (i,g) :: u) 1 := by
      intro u hu
      exact ⟨simple_cons _ _ hg hu,(Nat.add_comm 1 u.length).symm⟩
    exact ((ia ha.1 s).chain (ib ha.2 (s+1))).chain ht

end DyadicRank.StoredNet
