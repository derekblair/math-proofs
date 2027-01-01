import MathProofs.Erdos151.RamseyFullSideColumns

/-! For every ordered triple of profiles, either deleting a blank
leaves a vertex of degree above four, or two independent blanks and
two private vertices have three simultaneous nonneighbors. -/
namespace Erdos151.MarkSums.FullSide

abbrev Index := Fin 5

def apart : List (Index × Index) :=
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,0),(2,1),
   (2,4),(3,0),(3,1),(3,4),(4,0),(4,1),(4,2),(4,3)]

def cross : List (Index × Index) := [(0,2),(0,3),(1,2),(1,3)]

def base (i : Index) : ℕ := if i = 4 then 0 else 1

theorem pair_data : (∀ p ∈ apart, p.1 ≠ p.2 ∧ ¬ paired p.1 p.2 ∧
    base p.1 = (Finset.univ.filter fun j => paired p.1 j).card) ∧
    ∀ p ∈ cross, p ∈ apart := by decide +kernel

def remains (p : Index × Index) (n : ℕ) : ℕ :=
  if n.testBit p.1.val && !n.testBit p.2.val then 1 else 0

def tooMany (g h k : List ℕ) : Bool :=
  apart.any fun p => decide
    (4 < base p.1 + bill g (remains p) + bill h (remains p) + bill k (remains p))

def misses (p : Index × Index) (n : ℕ) : Bool :=
  !(n.testBit p.1.val || n.testBit p.2.val)

def obstructionAt (p : Index × Index) (g h k : List ℕ) : Bool :=
  g.any fun a => misses p a && (h.any fun b =>
    misses p b && overlap a b &&
    (g.any fun c => misses p c && decide (a ≠ c) && overlap c b) &&
    (h.any fun d => misses p d && decide (b ≠ d) && overlap d a) &&
    (k.any fun e => misses p e && overlap e a && overlap e b))

def found (g h k : List ℕ) : Bool := cross.any fun p => obstructionAt p g h k

def check (g h k : List ℕ) : Bool := tooMany g h k || found g h k || found g k h

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem checked : six.all (fun g => six.all fun h =>
    (six ++ seven).all fun k => check g h k) = true := by decide +kernel

theorem reject {g h k : List ℕ} (a : g ∈ profiles 6) (b : h ∈ profiles 6)
    (c : k ∈ profiles 6 ∨ k ∈ profiles 7) :
    tooMany g h k = true ∨ found g h k = true ∨ found g k h = true := by
  rw [list_six] at a b
  rw [list_six,list_seven] at c
  have u := List.all_eq_true.mp checked g a
  have v := List.all_eq_true.mp u h b
  have w := List.all_eq_true.mp v k (List.mem_append.mpr c)
  simpa only [check,Bool.or_eq_true,or_assoc] using w

end Erdos151.MarkSums.FullSide
