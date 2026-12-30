import MathProofs.DyadicRank.StoredBindFill
import MathProofs.DyadicRank.StoredBindEval

/-! Two contiguous rows of shared inputs and one main expression.
The row length is independent of the vertex count.
Only the final copy contributes extra instructions. -/
namespace DyadicRank.StoredBind
open Tape Tape.Formula Tape.Ram
open StoredJet (Site Program)
variable {n p m : ℕ} {R : Type} [CommRing R]

def finish (I : Type) (n k : ℕ) : Code (File I k) :=
  let j := slot I k 0
  [(j,.const 1),(j,.mul j (slot I k (2*n+1)))]

def program (f : Aux m → Formula (Site n p)) (g : Formula (Site n p ⊕ Aux m)) :
    Program n p :=
  let k := g.size + mass f
  ⟨k,fill k f (order m) (body k g (2*m+1) (finish (Site n p) m k))⟩

theorem program_eq (f : Aux m → Formula (Site n p)) (g : Formula (Site n p ⊕ Aux m))
    (v : Site n p → R) :
    StoredSynth.result (program f g) v =
      value (Sum.elim v (fun a => value v (f a))) g := by
  let k := g.size + mass f
  let w := Sum.elim v (fun a => value v (f a))
  obtain ⟨hf,hg⟩ := room f g
  obtain ⟨x,ht,hi,_,ha⟩ := fill_run f hf (order m) (ascending m) (initial k v)
  have hx : ∀ i, x (source m k i) = w i := by
    intro i
    cases i with
    | inl j => exact hi j
    | inr a => exact ha a (listed a)
  obtain ⟨y,hs,_,_,he⟩ := body_run w g (2*m+1) le_rfl hg x hx
  have hk : 2*m+1 ≤ k := (Nat.le_add_right _ _).trans hg
  have hn := (slot_ne (Site n p) (Nat.succ_pos _) hk).symm
  change run (fill k f (order m) (body k g (2*m+1) (finish (Site n p) m k)))
    (initial k v) (slot (Site n p) k 0) = value w g
  rw [ht,hs]
  simp only [finish,run,eval,Function.update_self,Function.update_of_ne hn,
    Int.cast_one,one_mul]
  exact he

theorem program_spec (f : Aux m → Formula (Site n p)) (g : Formula (Site n p ⊕ Aux m))
    (hf : ∀ a, SimpleFormula (f a)) (hg : SimpleFormula g) :
    SimpleCode (program f g).code ∧
      (program f g).code.length = g.size + (∑ a, (f a).size) + 2 ∧
      (program f g).k+1 ≤ (program f g).code.length := by
  let k := g.size + mass f
  let j := slot (Site n p) k 0
  have hs : SimpleCode (finish (Site n p) m k) :=
    simple_cons j (.const 1) (Or.inr (Or.inl rfl))
      (SimpleCode.single j (.mul j (slot (Site n p) k (2*m+1))) True.intro)
  obtain ⟨hb,hl⟩ := body_spec g hg (2*m+1) _ hs
  obtain ⟨ha,he⟩ := fill_spec f hf (order m) _ hb
  have hv : (program f g).code.length = k + 2 := by
    rw [hl] at he
    change (program f g).code.length = mass f + (g.size + 2) at he
    rw [he]
    unfold k
    omega
  exact ⟨ha,hv.trans (by unfold k; rw [mass_eq]),(Nat.le_succ (k+1)).trans_eq hv.symm⟩

end DyadicRank.StoredBind
