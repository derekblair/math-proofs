import MathProofs.HasseJump.WeightedSoundness
import MathProofs.HasseJump.AnnotationProgram

/-! # A single numerical packet for all signed winner queries

The directory stores one bit per root cell and uses column zero.
Neither the optimum nor the weights are written as unary numbers.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open CountProgram (integerLine integers run_exact)
open CountProgram.Builder (Names Keeps relative)
open CountProgram.Guarded (strip)
open Binary (Word)
open SignedDecisions (clip)
open Sparse (Ledger)
open Sparse.Circuit (Directory Packet Writer Works literal literal_works matrix transfer cross
  selectCells read_sum ask)
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

def compile (xs : List V) (ks : List K) (w : V × V → ℤ) : Term V K → Writer (Cell V K)
  | .empty _ => literal 0 (fun _ : Unit => []) (fun _ => some (start V K))
  | .leaf v i => literal 2 Counter.leafBits (flags xs v i)
  | .paint i j t => transfer (book xs ks w t)
      (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t)) (compile xs ks w t)
  | .link i j t => transfer (book xs ks w t)
      (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t)) (compile xs ks w t)
  | .fork l r =>
    let a := book xs ks w l
    let b := book xs ks w r
    let m := Sparse.panel ks
    transfer ((a.prod b).prod (m.prod m)) (merge xs w l r (table xs (clip w) (.fork l r)))
      (cross (a.prod b) (m.prod m) (cross a b (compile xs ks w l) (compile xs ks w r))
        (cross m m (matrix ks) (matrix ks)))

theorem compile_works (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) :
    Works (book xs ks w t) (compile xs ks w t) := by
  induction t with
  | empty i => exact literal_works 0 (fun _ : Unit => []) (fun _ => some (start V K))
  | leaf v i => exact literal_works 2 Counter.leafBits (flags xs v i)
  | paint i j t ih =>
    exact ih.transfer (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t))
  | link i j t ih =>
    exact ih.transfer (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t))
  | fork l r il ir =>
    have m : Works (Sparse.panel ks) (matrix ks) := literal_works _ (cells ks) id
    exact ((il.cross ir).cross (m.cross m)).transfer
      (merge xs w l r (table xs (clip w) (.fork l r)))

def directory (target : ℕ) (a : Ledger (Cell V K)) (i : Cell V K → CountProgram.Builder.Names) : Directory :=
  a.layout.map fun u => ((i u).1,finalBit target u,0)

def prepare (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) : Packet :=
  let a := book xs ks w t
  let b := compile xs ks w t 0 []
  (a.width,b.1,directory (value xs (clip w) t) a b.2)

theorem root_eq (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) (p : Word) :
    let q := prepare xs ks w t
    let code := strip p q.2.1
    integerLine (integers code) (relative code (selectCells (decide (p.length ≤ q.1)) 0 q.2.2)) =
      (count xs ks w t p : ℤ) := by
  let a := book xs ks w t
  let b := compile xs ks w t 0 []
  let target := value xs (clip w) t
  let good := fun u : Cell V K =>
    decide (p.length ≤ a.width) && finalBit target u && decide ((0 : ℕ) = 0)
  have ok := compile_works xs ks w t
  obtain ⟨base,rows⟩ := ok.run p 0 [] (Keeps.refl [])
  rw [List.drop_zero] at rows
  have h := read_sum ok.dom base p b.2 rows good
  have eq : a.eval p (fun u => if good u then 1 else 0) = count xs ks w t p := by
    unfold count
    apply congrArg (a.eval p)
    funext u
    simp [good,a,target]
  rw [eq] at h
  change integerLine (integers (strip p b.1)) (relative (strip p b.1)
    (selectCells (decide (p.length ≤ a.width)) 0 (directory target a b.2))) = _
  rw [selectCells,directory,List.flatMap_map]
  exact h _ (Keeps.refl _)

theorem ask_eq (xs : List V) {ks : List K} (w : V × V → ℤ)
    (all : ∀ i, i ∈ ks) (t : Term V K) (p : Word) :
    Binary.value (ask (prepare xs ks w t) 0 p) = count xs ks w t p := by
  have le : count xs ks w t p ≤ ∑ x ∈ (book xs ks w t).query p, x.2 := by
    simp only [count,Ledger.eval]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp
  have pos : 0 < 2^(book xs ks w t).width := Nat.pow_pos (by decide)
  refine run_exact (root_eq xs ks w t p) ?_
  change count xs ks w t p < 2^((book xs ks w t).width+1)
  rw [pow_succ]
  have := le.trans ((accounts xs w all t).mass p)
  omega

end
end HasseJump.Clique.Verifier.Weighted.Ties
