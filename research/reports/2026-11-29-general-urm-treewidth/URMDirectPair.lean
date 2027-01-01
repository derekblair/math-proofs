import URMDirectSingle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open CodeGen.Roster Linker.Producer

variable {b : ℕ} {vs : List (State b)}
    (a : Param b) (w n m : ℕ) (g : ∀ v ∈ vs, Good v)

abbrev Inner (vs : List (State b)) := Meter × Clock b × Source vs

/-- The outer frame is opened and closed once per left key.
Even an empty right table must emit a zero-length list. -/
def inner (k : Key b) (s : Inner vs) : Inner vs :=
  let r := repeatable s.2.1 s.2.2 g (onPair a w n m k)
    (fun v => billed (emitJoin w n m (row k) v) (joinFee a (row k) v))
    (onPair_eq a w n m k) (enter s.1.1,s.1.2)
  ((leave r.1.1.1,r.1.1.2+r.1.2),r.2)

def nestedFee (vs : List (State b)) (u : State b) :=
  frames vs + (vs.map (joinFee a u)).sum

def model (u : State b) (s : Inner vs) : Inner vs :=
  (billed (single s.2.2 g (emitJoin w n m u)) (nestedFee a vs u) s.1,s.2)

theorem inner_eq (k : Key b) :
    inner a w n m g k = model a w n m g (row k) := by
  funext s
  simp only [inner,repeatable_eq,bill_eq]
  simp only [model,billed,nestedFee,frames,single,sweep_eq]
  rw [add_assoc,add_comm (TableTape.Child.twice _ _)]

theorem model_eq (us : List (State b)) (d : Clock b) (s : Source vs) (z : Bank) (p : ℕ) :
    us.foldr (model a w n m g) ((z,p),d,s) =
      ((us.foldr (grouped fun u => single s g (emitJoin w n m u)) z,
        p+(us.map (nestedFee a vs)).sum),d,s) := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.foldr_cons,ih,List.foldr_cons,List.map_cons,List.sum_cons]
    simp only [model,billed,grouped,add_assoc]
    rw [add_comm (nestedFee a vs u)]

theorem nestedFee_eq (u : State b) :
    nestedFee a vs u = frames vs+4*vs.length+testSum a.val u vs := by
  unfold nestedFee joinFee
  rw [plus_mark 4 (fun v : State b => pairSetup a.val u v + Align.twoBill u.2.2 v.2.2)]
  rw [add_assoc] <;> rfl

theorem pair_fee (us vs : List (State b)) :
    frames us+(us.map (nestedFee a vs)).sum = pairCost a.val us vs := by
  have e : nestedFee a vs =
      fun u => frames vs+4*vs.length+testSum a.val u vs := funext (nestedFee_eq a)
  rw [e,plus_mark (frames vs+4*vs.length) (fun u => testSum a.val u vs)]
  rw [mul_comm (frames vs+4*vs.length),← add_assoc] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.inner_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.model_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.nestedFee_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.pair_fee
