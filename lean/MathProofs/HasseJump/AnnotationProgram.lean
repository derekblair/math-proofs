import MathProofs.HasseJump.AnnotationCompose
import MathProofs.HasseJump.AnnotationSparseIndex

/-! # A single numerical program for all annotation queries

Every fork emits the child product, both panel blocks, the panel
product, the full product and a final fibre sum. Only the flags
and panel choices inspect a prefix. The root directory stores a
positive cell name, an acceptance bit and a size for each row.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open CountProgram CountProgram.Builder CountProgram.Guarded
open Binary (Word value)

abbrev Directory := List (ℕ × Bool × ℕ)
abbrev Packet := ℕ × Program × Directory

def selectCells (ok : Bool) (j : ℕ) (d : Directory) : Line :=
  d.flatMap fun e => wire e.1 (ok && e.2.1 && decide (e.2.2 = j))

def ask (q : Packet) (j : ℕ) (w : Word) : Word :=
  let p := strip w q.2.1
  CountProgram.run (q.1+1) p (relative p (selectCells (decide (w.length ≤ q.1)) j q.2.2))

def index (q : Packet) (j : ℕ) := BinaryIndex.run (ask q j) q.1

theorem ask_length (q : Packet) (j : ℕ) (w : Word) : (ask q j w).length = q.1+1 :=
  line_length _ _ _

noncomputable section
variable {V K : Type} [DecidableEq K] [Fintype K]

local instance : DecidableEq ((Row K × Row K) × Panel K × Panel K) := by
  letI : DecidableEq (Row K × Row K) := inferInstance
  letI : DecidableEq (Panel K × Panel K) := inferInstance
  infer_instance

def matrix (ks : List K) : Writer (Panel K) :=
  literal (ks.length * ks.length) (cells ks) id

def fork (ks : List K) (a b : Ledger (Row K)) (s t : Writer (Row K)) : Writer (Row K) :=
  let m := panel ks
  transfer ((a.prod b).prod (m.prod m)) joinRows
    (cross (a.prod b) (m.prod m) (cross a b s t) (cross m m (matrix ks) (matrix ks)))

def compile (ks : List K) : Term V K → Writer (Row K)
  | .empty _ => literal 0 (fun _ : Unit => []) (fun _ => (blank K,0))
  | .leaf _ i => literal 2 Counter.leafBits (leaf i)
  | .paint i j t =>
    transfer (table ks t) (advance (Term.recode i j) (fun _ _ => false)) (compile ks t)
  | .link i j t =>
    transfer (table ks t) (advance id (fun a b => decide (a = i ∧ b = j))) (compile ks t)
  | .fork l r => fork ks (table ks l) (table ks r) (compile ks l) (compile ks r)

theorem compile_works (ks : List K) (t : Term V K) :
    Works (table ks t) (compile ks t) := by
  induction t with
  | empty i => exact literal_works 0 (fun _ : Unit => []) (fun _ => (blank K,0))
  | leaf v i => exact literal_works 2 Counter.leafBits (leaf i)
  | paint i j t ih => exact ih.transfer (advance (Term.recode i j) (fun _ _ => false))
  | link i j t ih => exact ih.transfer (advance id (fun a b => decide (a = i ∧ b = j)))
  | fork l r il ir =>
    have m : Works (panel ks) (matrix ks) := literal_works _ (cells ks) id
    exact ((il.cross ir).cross (m.cross m)).transfer joinRows

def directory (a : Ledger (Row K)) (i : Row K → Builder.Names) : Directory :=
  a.layout.map fun u => ((i u).1,pass u.1,u.2)

def prepare (ks : List K) (t : Term V K) : Packet :=
  let a := table ks t
  let b := compile ks t 0 []
  (a.width,b.1,directory a b.2)

theorem root_eq (ks : List K) (t : Term V K) (j : ℕ) (w : Word) :
    let q := prepare ks t
    let p := strip w q.2.1
    integerLine (integers p) (relative p (selectCells (decide (w.length ≤ q.1)) j q.2.2)) =
      (Sparse.count ks t w j : ℤ) := by
  let a := table ks t
  let b := compile ks t 0 []
  let good := fun u : Row K => decide (w.length ≤ a.width) && pass u.1 && decide (u.2 = j)
  have ok := compile_works ks t
  obtain ⟨base,rows⟩ := ok.run w 0 [] (Keeps.refl [])
  rw [List.drop_zero] at rows
  have h := read_sum ok.dom base w b.2 rows good
  have eq : a.eval w (fun u => if good u then 1 else 0) = Sparse.count ks t w j := by
    unfold Sparse.count
    apply congrArg (a.eval w)
    funext u
    simp only [good,a,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rw [eq] at h
  change integerLine (integers (strip w b.1)) (relative (strip w b.1)
    (selectCells (decide (w.length ≤ a.width)) j (directory a b.2))) = _
  rw [selectCells,directory,List.flatMap_map]
  exact h _ (Keeps.refl _)

theorem ask_eq {ks : List K} (all : ∀ i, i ∈ ks) (t : Term V K) (j : ℕ) (w : Word) :
    value (ask (prepare ks t) j w) = Sparse.count ks t w j := by
  have le : Sparse.count ks t w j ≤ ∑ x ∈ (table ks t).query w, x.2 := by
    simp only [Sparse.count,Ledger.eval]
    apply Finset.sum_le_sum
    intro x _
    split <;> simp
  have pos : 0 < 2^(table ks t).width := Nat.pow_pos (by decide)
  refine run_exact (root_eq ks t j w) ?_
  change Sparse.count ks t w j < 2^((table ks t).width+1)
  rw [pow_succ]
  have := le.trans (mass all t w)
  omega

end
end HasseJump.Clique.Verifier.Sparse.Circuit
