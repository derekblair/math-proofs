import MathProofs.DyadicRank.StoredBindLayout

/-! The right input of an input copy can now be a completed
auxiliary cell. Every gate is consed onto the supplied suffix. -/
namespace DyadicRank.StoredBind
open Tape Tape.Formula Tape.Ram
variable {n k : ℕ} {I : Type}

def body (k : ℕ) : Formula (I ⊕ Aux n) → ℕ → Code (File I k) → Code (File I k)
  | .lit z, s, tail => (slot I k s,.const z) :: tail
  | .leaf i, s, tail =>
    let j := slot I k s
    (j,.const 1) :: (j,.mul j (source n k i)) :: tail
  | .node m a b, s, tail =>
    let j := slot I k s
    let l := slot I k (s+1)
    let g := if m then Gate.mul j l else Gate.add j l
    body k a s (body k b (s+1) ((j,g) :: tail))

theorem simple_cons {J : Type} (j : J) (g : Gate J) (h : Simple g)
    {tail : Code J} (ht : SimpleCode tail) : SimpleCode ((j,g) :: tail) :=
  (SimpleCode.single j g h).append ht

theorem body_spec (g : Formula (I ⊕ Aux n)) (hg : SimpleFormula g) (s : ℕ)
    (tail : Code (File I k)) (ht : SimpleCode tail) :
    SimpleCode (body k g s tail) ∧ (body k g s tail).length = g.size + tail.length := by
  induction g generalizing s tail with
  | lit z =>
    rw [body,size,List.length_cons,Nat.add_comm 1]
    exact ⟨simple_cons (slot I k s) (.const z) hg ht,rfl⟩
  | leaf i =>
    rw [body,size,List.length_cons,List.length_cons,Nat.add_comm 2]
    let j := slot I k s
    exact ⟨simple_cons j (.const 1) (Or.inr (Or.inl rfl))
      (simple_cons j (.mul j (source n k i)) True.intro ht),rfl⟩
  | node m a b ia ib =>
    let j := slot I k s
    let l := slot I k (s+1)
    let t := if m then Gate.mul j l else Gate.add j l
    have hs : Simple t := by unfold t; cases m <;> exact True.intro
    obtain ⟨hb,hl⟩ := ib hg.2 (s+1) _ (simple_cons j t hs ht)
    obtain ⟨ha,he⟩ := ia hg.1 s _ hb
    rw [body,size]
    refine ⟨ha,he.trans ?_⟩
    rw [hl,List.length_cons]
    omega

end DyadicRank.StoredBind
