import MathProofs.HasseJump.AnnotationLedgerBlock
import MathProofs.HasseJump.AnnotationSparseReport
import MathProofs.HasseJump.AnnotationTable

/-! # Grouped queries using finite data at every node

The only local choices are flag pairs and Boolean matrices. No
enumeration of all possible reports or all answer words is needed.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Term

abbrev Row (K : Type) := Report K × ℕ

variable {V K : Type}

def readRow (x : Row K) : Counter.Row K := (read x.1,x.2)

variable [DecidableEq K]

scoped instance : DecidableEq (Report K) := by
  letI := engine.eq (Ports K)
  unfold Report
  infer_instance

def leaf (i : K) (x : Bool × Bool) : Row K := (atom (i,x),x.2.toNat)

private theorem initial (K : Type) [DecidableEq K] :
    (Ledger.literal 0 (fun _ : Unit => []) (fun _ => ((blank K,0) : Row K))).Matches
      (Block.literal 0 (Counter.nilRows K)) readRow := by
  have h := Ledger.nil_matches ((blank K,0) : Row K) readRow
  have e : readRow (blank K,0) = (Script.run .empty,0) := Prod.ext (read_blank K) rfl
  rw [e] at h
  exact h

private theorem flags (i : K) :
    (Ledger.literal 2 Counter.leafBits (leaf i)).Matches
      (Block.literal 2 (Counter.leafRows i)) readRow := by
  have inj : Function.Injective Counter.leafBits := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    simp only [Counter.leafBits,List.cons.injEq] at eq
    exact Prod.ext eq.1 eq.2.1
  have h := Ledger.literal_matches 2 Counter.leafBits (leaf i) readRow inj
  have e : (fun x => readRow (leaf i x)) =
      (fun x : Bool × Bool => (Script.run (.leaf (i,x.1,x.2)),x.2.toNat)) := by
    funext x
    exact Prod.ext (read_atom (i,x)) rfl
  rw [e] at h
  exact h

variable [Fintype K]

def advance (f : K → K) (r : Panel K) (x : Row K) : Row K := (step f r x.1,x.2)

def joinRows (x : (Row K × Row K) × Panel K × Panel K) : Row K :=
  (combine x.2.1 x.2.2 x.1.1.1 x.1.2.1,x.1.1.2 + x.1.2.2)

def panel (ks : List K) : Ledger (Panel K) :=
  Ledger.literal (ks.length * ks.length) (cells ks) id

def table (ks : List K) : Term V K → Ledger (Row K)
  | .empty _ => Ledger.literal 0 (fun _ : Unit => []) (fun _ => (blank K,0))
  | .leaf _ i => Ledger.literal 2 Counter.leafBits (leaf i)
  | .paint i j t => (table ks t).map (advance (recode i j) (fun _ _ => false))
  | .link i j t => (table ks t).map (advance id (fun a b => decide (a = i ∧ b = j)))
  | .fork l r =>
    let m := panel ks
    (((table ks l).prod (table ks r)).prod (m.prod m)).map joinRows

theorem table_matches {ks : List K} (all : ∀ i, i ∈ ks) (t : Term V K) :
    (table ks t).Matches (Counter.table ks t) readRow := by
  induction t with
  | empty i => exact initial K
  | leaf v i => exact flags i
  | paint i j t ih =>
    refine ih.map (advance (recode i j) (fun _ _ => false))
      (Counter.advance (recode i j) (fun _ _ => False)) readRow ?_
    intro x
    have e : request (fun _ _ : K => false) = (fun _ _ => False) := by
      funext a b
      simp [request]
    simp only [readRow,advance,Counter.advance,read_step,e]
  | link i j t ih =>
    refine ih.map (advance id (fun a b => decide (a = i ∧ b = j)))
      (Counter.advance id (rect true i j)) readRow ?_
    intro x
    have e : request (fun a b => decide (a = i ∧ b = j)) = rect true i j := by
      funext a b
      simp [request,rect]
    simp only [readRow,advance,Counter.advance,read_step,e]
  | fork l r il ir =>
    have m : (panel ks).Matches (Counter.matrixBlock ks) id :=
      Ledger.literal_matches _ (cells ks) id id (Counter.cells_injective all)
    refine ((il.prod ir).prod (m.prod m)).map joinRows Counter.combine readRow ?_
    intro x
    exact Prod.ext (read_combine x.2.1 x.2.2 x.1.1.1 x.1.2.1) rfl

end HasseJump.Clique.Verifier.Sparse
