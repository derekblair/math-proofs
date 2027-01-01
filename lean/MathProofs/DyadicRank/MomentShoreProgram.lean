import MathProofs.DyadicRank.MomentShoreRoles
import MathProofs.DyadicRank.MomentShoreSize
import MathProofs.DyadicRank.MomentSingleBits

/-! Use the measured program size for the allocation. Neither the
rank bound nor a factorization is an argument of the writer. -/
noncomputable section
namespace DyadicRank.MomentShore
open Tape.Formula Sieve Sieve.Pinned
open Batch (bits)
open Cache (readInts)
variable {n p r : ℕ}

def program (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) : MomentSingle.Expr n p :=
  if n = 0 then .lit 0 else formula N (need p) o

theorem program_agrees (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    MomentSingle.Agrees (program o N p) N := by
  intro R _ z
  by_cases he : n = 0
  · subst n
    simp [program,value,value_circuit]
  · let v : Fin n := ⟨0,Nat.pos_of_ne_zero he⟩
    rw [program,ite_eq_right he,formula_value N (need p) z v,root_mass]

theorem program_simple (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    Tape.Ram.SimpleFormula (program o N p) := by
  unfold program
  split
  · exact Or.inl rfl
  · exact build_simple _ _ _ _ _ _

theorem program_size (o : Order (Fin n)) (N : Route.Input n) (p : ℕ)
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    (program o N p).size ≤ allowance (2+p) r (depth o) (2+p) := by
  unfold program
  split
  · exact allowance_pos _ _ _ _
  · simpa only [Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
      formula_size N (need p) o h

def write (o : Order (Fin n)) (N : Route.Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let f := program o N p
  MomentSingle.writeProgram f.size M f w old

theorem measured (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    let y := write o N M w old
    let L := (program o N p).size
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ MomentSingle.price n L (bits n) (bits L) (bits M) p :=
  MomentSingle.program_bits o N hn _ M _ (program_agrees o N p)
    (program_simple o N p) le_rfl w hm hw old

end DyadicRank.MomentShore
