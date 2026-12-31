import URMPostorderGraphScript
import URMPostorderTrialLookup

/-!
Turn a reverse script into a forward operand-style tape and produce
the actual unary node clock. A symbol is two parallel stack bits.
No instruction, length or address is inspected by the controller.
-/
namespace URMBitRun.Graph.Count
open Trial Lookup Script

structure State where
  pending : Tape
  script : Tape
  nodes : Nat
  deriving DecidableEq, Repr

def step : State → Option State
  | ⟨[],_,_⟩ => none
  | ⟨z::zs,t,n⟩ => some ⟨zs,z::t,if z.isNone then n+1 else n⟩

def cells (s : State) := 2*(s.pending.length+s.script.length)+s.nodes

def marks (xs : Tape) := (xs.filter Option.isNone).length

private theorem turn (xs ys : Tape) (n : Nat) :
    Run step ⟨xs,ys,n⟩ xs.length ⟨[],xs.reverse ++ ys,n + marks xs⟩ := by
  induction xs generalizing ys n with
  | nil => exact .nil _
  | cons z zs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    have add : n + marks (z::zs) = (if z.isNone then n+1 else n) + marks zs := by
      cases z <;> simp [marks] <;> omega
    rw [add]
    exact .next rfl (ih _ _)

theorem ends (xs : List Word) : marks (encode xs).reverse = xs.length := by
  have eq : marks (encode xs) = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have clean : (x.reverse.map some).filter Option.isNone = [] := by
        apply List.filter_eq_nil_iff.mpr
        simp; grind
      unfold marks encode at *
      rw [List.flatMap_cons,frame,List.filter_append,List.filter_append,clean]
      simp [ih]
  simpa only [marks,List.filter_reverse,List.length_reverse] using eq

/-- The output size is attained, even for a tape of empty frames. -/
theorem scan (xs : List Word) :
    let tape := encode xs
    Span step cells (2*tape.length+xs.length)
      ⟨tape.reverse,[],0⟩ tape.length ⟨[],tape,xs.length⟩ := by
  intro tape
  have r := turn (encode xs).reverse [] 0
  rw [ends,List.reverse_reverse,List.append_nil,Nat.zero_add,List.length_reverse] at r
  have bound {s t : State} {n : Nat} (u : Run step s n t) :
      Span step cells (cells t) s n t := by
    induction u with
    | nil => exact .stop (Nat.le_refl _)
    | @next s v t n e _ ih =>
      have le : cells s ≤ cells v := by
        unfold step at e
        split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
        subst v; simp only [cells,List.length_cons]; split <;> omega
      exact .next (Nat.le_trans le (ih.bound (.nil _) (Nat.zero_le _))) e ih
  simpa only [cells,List.length_nil,Nat.zero_add] using bound r

theorem script {p w t : Nat} (d : Code p w t) (write : Cmd t → Word) :
    let tape := encode ((emit d []).map write)
    Span step cells (2*tape.length+d.nodes) ⟨tape.reverse,[],0⟩ tape.length
      ⟨[],tape,d.nodes⟩ := by
  simpa only [List.length_map,length_emit,List.length_nil,Nat.add_zero] using
    scan ((emit d []).map write)

end URMBitRun.Graph.Count

#print axioms URMBitRun.Graph.Count.step
#print axioms URMBitRun.Graph.Count.ends
#print axioms URMBitRun.Graph.Count.scan
#print axioms URMBitRun.Graph.Count.script
