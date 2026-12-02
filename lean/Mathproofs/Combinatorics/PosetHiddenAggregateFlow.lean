import Mathlib

namespace PosetHiddenAggregateFlow

private def pos : List Nat → Nat → Nat
  | [], _ => 0
  | a :: tail, x => if a = x then 0 else 1 + pos tail x

private def hidden : List (Nat × Nat) :=
  [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)]

private def incomparable : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4),
    (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

private def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: rest => (x :: a :: rest) :: (insertEverywhere x rest).map (fun w => a :: w)

private def allOrders : List Nat → List (List Nat)
  | [] => [[]]
  | a :: rest => (allOrders rest).flatMap (insertEverywhere a)

private def extensions : List (List Nat) :=
  (allOrders (List.range 6)).filter fun w =>
    decide (pos w 0 < pos w 4 ∧ pos w 0 < pos w 5 ∧ pos w 1 < pos w 5)

private def signature (w : List Nat) : Nat :=
  hidden.reverse.foldl (fun t (a, b) => 2 * t + (if pos w b < pos w a then 1 else 0)) 0

private def extra : Nat → Nat
  | 0 => 6
  | 1 => 1
  | 3 => 1
  | 5 => 14
  | 54 => 1
  | 62 => 38
  | 64 => 1
  | 65 => 1
  | 80 => 14
  | 96 => 1
  | _ => 0

private def weightedCount (test : List Nat → Bool) : Nat :=
  extensions.foldl (fun s w => if test w then s + 1 + 16 * extra (signature w) else s) 0

private def reversals : List Nat :=
  incomparable.map fun (a, b) => weightedCount fun w => decide (pos w b < pos w a)

private def forwardGates : List Nat :=
  hidden.map fun (a, b) => weightedCount fun w => pos w a + 1 == pos w b

private def reverseGates : List Nat :=
  hidden.map fun (a, b) => weightedCount fun w => pos w b + 1 == pos w a

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
/-- Exact data of the weighted counterexample to aggregate conservation, not a
counterexample to the uniform linear extension conjecture. -/
theorem fixture_certificate :
    extensions.length = 150 ∧
    weightedCount (fun _ => true) = 3590 ∧
    reversals = [1180, 874, 810, 1062, 1174, 638, 1195, 1174, 810, 1062, 874, 1180] ∧
    forwardGates = [697, 729, 505, 628, 505, 729, 697] ∧
    reverseGates = [697, 729, 505, 628, 505, 729, 697] := by
  decide

theorem strict_minority_certificate :
    (reversals.all fun m => decide (3 * m < weightedCount (fun _ => true))) = true :=
  by
    rcases fixture_certificate with ⟨_, htotal, hrev, _, _⟩
    rw [hrev, htotal]
    decide

#print axioms fixture_certificate
#print axioms strict_minority_certificate

end PosetHiddenAggregateFlow
