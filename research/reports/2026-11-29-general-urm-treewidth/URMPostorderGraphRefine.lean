import URMPostorderGraphTyped
import URMPostorderGraphIntegrated

/-!
Lift the single-command laws to all typed tables, and to the concrete
answer on the packet. No permutation, associativity or noncancellation
assumption is needed for this simulation.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Typed
open Trial Script
variable {K V : Type} [DecidableEq K] {p w t j h R : Nat}
  {a : Algebra K V t} {c : Codec K V j} {best : Keyed.Best} {branch : Keyed.Branch t j}

private theorem one (law : Laws a c best branch h) (u : Unary t) (xs : Rows K V) :
    combine (Keyed.rules best branch) h (.one u) (xs.map (row c)) dummy =
      (collect a (xs.flatMap (single a u))).map (row c) := by
  have rawEq : raw h (xs.map (row c)) dummy (branch (.one u)) =
      (xs.flatMap (single a u)).map (encode c) := by
    simp only [raw,show dummy = [[]] from rfl,List.flatMap_map,List.flatMap_singleton,law.one,List.map_flatMap]
  rw [combine,Keyed.packed,rawEq,show (Keyed.rules best branch).put = Keyed.insert j best from rfl,
      Keyed.collect_eq,collect_eq law,List.map_map]
  rfl

theorem tables (law : Laws a c best branch h) (d : Code p w t) :
    table (Keyed.rules best branch) h d = (solve a d).map (row c) := by
  induction d with
  | leaf =>
    rw [table,combine,Keyed.packed,raw,show dummy = [[]] from rfl,List.flatMap_singleton,List.flatMap_singleton,
      law.leaf,show (Keyed.rules best branch).put = Keyed.insert j best from rfl,
      Keyed.collect_eq,collect_eq law,List.map_map]
    rfl
  | add _ i u ih => rw [table,ih]; exact one law (.add i) _
  | drop _ i u ih => rw [table,ih]; exact one law (.drop i) _
  | edge e i k u ih =>
    rw [table,ih]
    exact one law (.edge i k e.2.1 e.2.2.1 e.2.2.2.toInt) _
  | join l r il ir =>
    have rawEq : raw h ((solve a l).map (row c)) ((solve a r).map (row c)) (branch .join) =
        ((solve a l).flatMap fun x => (solve a r).flatMap (pair a x)).map (encode c) := by
      simp only [raw,List.flatMap_map,law.join,List.map_flatMap]
    rw [table,il,ir,combine,Keyed.packed,rawEq,show (Keyed.rules best branch).put = Keyed.insert j best from rfl,
      Keyed.collect_eq,collect_eq law,List.map_map]
    rfl

theorem answer (law : Laws a c best branch h) (d : Code p w t) (q : K) (R : Nat) :
    Readout.answer best branch h (c.key q) R d =
      Readout.reply R ((probe q (solve a d)).map c.bits) := by
  have inv (xs : List (Keyed.Entry j)) : (xs.map Keyed.pack).map (Keyed.read j) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,Keyed.roundtrip,ih]
  have e := tables law d
  rw [Readout.root_table] at e
  have same : (solve a d).map (row c) = ((solve a d).map (encode c)).map Keyed.pack := by
    rw [List.map_map]; rfl
  rw [same] at e
  have decoded := congrArg (List.map (Keyed.read j)) e
  rw [inv,inv] at decoded
  rw [Readout.answer,← Readout.find_collect,decoded,probe_eq]

open Width

theorem packet (es : List (Row p w)) (tail : Word) (q : K)
    {alg : Algebra K V (width es)} {codec : Codec K V (key (width es+1))}
    {f : Keyed.Branch (width es) (key (width es+1))}
    (law : Laws alg codec best f (proposal (width es+1))) (lim : Ledger.Limited best f R) :
    let out := Readout.reply R ((probe q (solve alg (tree es))).map codec.bits)
    let z : Integrated.State := .probe tail.reverse (Readout.finish [] out)
    let g := Integrated.move w best f
    out.length = R+1 ∧
    ∃ n, n ≤ Integrated.time es tail R ∧
      Span g Integrated.cells (Integrated.peak es tail R)
        (.play (Setup.input es tail) (word (codec.key q)) R) n z ∧ g z = none := by
  have result := Integrated.run es tail (codec.key q) lim
  dsimp only at result
  erw [answer law (tree es) q R] at result
  exact result

end URMBitRun.Graph.Typed

#print axioms URMBitRun.Graph.Typed.tables
#print axioms URMBitRun.Graph.Typed.answer
#print axioms URMBitRun.Graph.Typed.packet
