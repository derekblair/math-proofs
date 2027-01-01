import URMPostorderGraphAttend

/-!
The two live lookup tapes are bounded by the ledger's frame allowance.
In addition to the gate charge, retain the parked tables and script.
One transition starts the readers. One returns from the gate and
performs the list update. Neither macro is a claim about bit cost.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Attend
open Trial Script Ledger
variable {t j w h R D C : Nat} {best : Keyed.Best} {branch : Keyed.Branch t j}
  {e : Env t} {x : Table}

def time (j h R : Nat) :=
  3*(j+(j+h))+5+2*((2*j+3)*frame j R+2*frame j R+2)

def space (t j h R D C : Nat) :=
  Teller.space t j R D C+2*(j+(j+h))+3+(6*frame j R+8)

private theorem lookup (a : Table) (bound : Switch.size a ≤ frame j R) :
    Lookup.time a j ≤ (2*j+3)*frame j R+2*frame j R+2 := by
  have len : a.length ≤ (Lookup.encode a).length := by
    clear bound
    induction a with
    | nil => exact Nat.zero_le _
    | cons u a ih =>
      simp only [Lookup.encode,List.flatMap_cons,Lookup.frame,List.length_append,
        List.length_cons,List.length_nil] at *
      omega
  have b := Nat.mul_le_mul_left (2*j+3) (Nat.le_trans len bound)
  unfold Lookup.time
  unfold Switch.size at bound
  omega

private theorem enter (w h : Nat) (best : Keyed.Best) (branch : Keyed.Branch t j)
    (live : e.1 ≠ []) (u : Word) (x : Table) :
    Dispatch.step (worker w h best branch) (u,Commit.result w e x) =
      some (inside (Trial.Cursor.file w e.1) (t+1) (parked e x)
        (u,Gate.ready j h,Lookup.tables (args e).1 (args e).2.1)) := by
  have nonempty : Trial.Cursor.file w e.1 ≠ [] := by
    intro nil
    have len := congrArg List.length nil
    cases eq : e.1 with
    | nil => exact live eq
    | cons c cs =>
      rw [eq] at len
      simp only [Trial.Cursor.file,List.map_cons,Lookup.encode,List.flatMap_cons,Lookup.frame,
        List.length_append,List.length_cons,List.length_nil] at len
      omega
  simp only [Dispatch.step,Commit.result]
  split
  · contradiction
  · rfl

theorem computes (lim : Limited best branch R) (w h D C : Nat) :
    Dispatch.Computes (worker w h best branch) cells best branch w h R D C
      (space t j h R D C) (time j h R) := by
  intro e x s live u len y
  have a := Nat.le_trans (Teller.capacity cells w e x false).1 (Teller.reserve s)
  have updated : Valid w j R D C e y :=
    {s with acc := Ledger.update lim s.acc e h (value u)}
  have z := Nat.le_trans (Teller.capacity cells w e y (decide (value u = 0))).2
    (Teller.reserve updated)
  let cs := Trial.Cursor.file w e.1
  let B := u.length+space t j h R D C
  have init : used (u,Commit.result w e x) ≤ B := by
    change u.length + Handoff.cells (Commit.bits cells) (Commit.result w e x) ≤ B
    unfold B space; omega
  have out : used (update w h best branch cs (t+1) (parked e x) (delivered j h e u)) ≤ B := by
    rw [correct _ _ _ _ _ _ _ len s.code]
    change u.length+Handoff.cells (Commit.bits cells)
      (Commit.post w e y (decide (value u = 0))) ≤ B
    unfold B space; omega
  have small : extra cs (t+1) (parked e x) ≤ Teller.space t j R D C := by
    refine Nat.le_trans ?_ a
    simp only [extra,cs,parked,Handoff.cells,Commit.result,Commit.bits,Commit.bank,
      Switch.credit,Switch.finish,List.length_nil]
    omega
  obtain ⟨l,r⟩ := operands s
  obtain ⟨n,le,run⟩ := Lookup.call j h (args e).1 (args e).2.1 u len
  have rate := lookup _ l
  have rate' := lookup _ r
  have route := fetch w h best branch cs (t+1) (parked e x) (L := B) run (by
    unfold B space Lookup.space
    unfold Switch.size at l r
    omega) out
  change Span _ _ _ _ _ (update w h best branch (Trial.Cursor.file w e.1) (t+1)
    (parked e x) (delivered j h e u)) at route
  rw [correct _ _ _ _ _ _ _ len s.code] at route
  exact ⟨n+1+1,by unfold time; omega,.next init (enter w h best branch live u x) route⟩

end URMBitRun.Graph.Attend

#print axioms URMBitRun.Graph.Attend.computes
