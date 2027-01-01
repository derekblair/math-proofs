import URMPostorderGraphLedger

/-!
Uniform return bounds and an exact desk at the next offer. A view
of the stack alone would not suffice to restart a physical worker.
At positive indices the return costs just the final transition. At
zero the entire close is charged, even on a rejected proposal.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Teller
open Trial Script Commit Ledger
variable {σ : Type} {w t j R D C n P : Nat} {x : Table} {e : Env t}

def space (t j R D C : Nat) :=
  t+20+2*C+7*frame j R+3*(D*(frame j R+1))

def time (j R C : Nat) := 3*C+5*frame j R+11

theorem reserve (s : Valid w j R D C e x) : allowance w e x ≤ space t j R D C := by
  obtain ⟨l,r⟩ := operands s
  have a := Ledger.size s.acc
  have u := Ledger.waiting s
  have c := s.tape
  simp only [space,allowance,Close.start,Close.cells,Close.mount,Trial.Cursor.start,
    Trial.Cursor.cells,Switch.beginClose,Switch.credit,List.length_nil,Switch.size] at *
  omega

theorem capacity (v : σ → Nat) (w : Nat) (e : Env t) (x : Table) (z : Bool) :
    Handoff.cells (bits v) (result w e x) ≤ allowance w e x ∧
    Handoff.cells (bits v) (post w e x z) ≤ allowance w e x := by
  simp only [Handoff.cells,result,post,bits,bank,Switch.finish,allowance,Close.cells,Close.start,
    Close.mount,Trial.Cursor.start,Trial.Cursor.cells,Switch.beginClose,Switch.credit,
    List.length_nil]
  omega

private theorem head (w : Nat) (cs : List (Cmd t)) :
    Trial.Cursor.head w cs ≤ (Trial.Cursor.file w cs).length := by
  cases cs with
  | nil => exact Nat.zero_le _
  | cons c cs =>
    simp only [Trial.Cursor.file,Trial.Cursor.head,List.map_cons,Lookup.encode,List.flatMap_cons,
      Lookup.frame,List.length_append,List.length_map,List.length_reverse]
    omega

theorem ticks (s : Valid w j R D C e x) (live : e.1 ≠ []) :
    Close.time w e x+1 ≤ time j R C := by
  have a := Nat.le_trans (head w e.1) s.tape
  obtain ⟨l,r⟩ := operands s
  have z := Ledger.size s.acc
  have last := save s live
  have b := Nat.le_trans (head w e.1.tail) last.tape
  obtain ⟨u,v⟩ := operands last
  unfold Close.time Switch.time time
  omega

variable (f : Handler (DeskOf σ)) (v : σ → Nat)

/-- Lift the cursor/switch span into a larger service budget, including
the last transition that transfers ownership back to the clock. -/
private theorem flush (u : Word) (b : Nat) {s z : Close.State} {K : Nat}
    (room : b+K+3 ≤ P) (r : Span Close.step Close.cells K s n z) (stop : Close.step z = none) :
    Call (handle f) (Handoff.cells (bits v)) (u.length+P)
      (u,flushing b s) n (u,⟨z.1.code,b,some (.ready z.2)⟩) := by
  induction r with
  | stop le =>
    exact .ret (by simp only [Handoff.cells,flushing,bits,List.length_nil]; omega)
      (by simp only [flushing,handle,stop])
  | next le a _ ih =>
    exact .more (by simp only [Handoff.cells,flushing,bits,List.length_nil]; omega)
      (by simp only [flushing,handle,a]) (ih stop)

def finish (w : Nat) (e : Env t) (x : Table) (i : Nat) : DeskOf σ :=
  if i = 0 then result w (Close.saved e x) [] else result w e x

theorem deliver (u : Word) (s : Valid w j R D C e x) (live : e.1 ≠ [])
    (room : space t j R D C ≤ P) :
    ∃ m, m ≤ (if value u = 0 then time j R C else 0) ∧
      Call (handle f) (Handoff.cells (bits v)) (u.length+P)
        (u,post w e x (decide (value u = 0))) m (u,finish w e x (value u)) := by
  have fit := Nat.le_trans (reserve s) room
  have pre := Nat.add_le_add_left
    (Nat.le_trans (capacity v w e x (decide (value u = 0))).2 fit) u.length
  by_cases zero : value u = 0
  · obtain ⟨m,c,l,code,_,r,stop⟩ := Close.transfer w e x s.safe live
    have z := flush f v u (t+1) fit r stop
    rw [code] at z
    rw [finish,ite_eq_left zero,ite_eq_left zero]
    refine ⟨m+1,Nat.le_trans (Nat.add_le_add_right l 1) (ticks s live),
      .more (t := (u,flushing (t+1) (Close.start w e x))) pre ?_ z⟩
    rw [decide_eq_true zero]
    rfl
  · refine ⟨0,Nat.zero_le _,.ret pre ?_⟩
    rw [decide_eq_false zero,finish,ite_eq_right zero]
    rfl

end URMBitRun.Graph.Teller

#print axioms URMBitRun.Graph.Teller.reserve
#print axioms URMBitRun.Graph.Teller.capacity
#print axioms URMBitRun.Graph.Teller.ticks
#print axioms URMBitRun.Graph.Teller.deliver
