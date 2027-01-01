import MathProofs.DyadicRank.StoredLayerCursor

/-! The same up token serves for a right child and the next
row. No end-of-row depth test, return address or lookahead is
needed by the consumer. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredSink (State)
open StoredNumber (Reg)
open Tape (Formula)
open Tape.Formula (size)
variable {I : Type} {n p k t s : ℕ}

def scan (A : ℕ) (f : I → Reg n p k) : List (Token I) → Live k t → Live k t
  | [], z => z
  | e::es, z => scan A f es (step A f e z)

theorem scan_append (A : ℕ) (f : I → Reg n p k) (es fs : List (Token I)) (z : Live k t) :
    scan A f (es ++ fs) z = scan A f fs (scan A f es z) := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => exact ih _

def tokens : Formula I → List (Token I)
  | .lit z => [.lit z]
  | .leaf i => [.leaf i]
  | .node m a b => tokens a ++ [.up] ++ tokens b ++ [.join m]

def stream : List (Formula I) → List (Token I)
  | [] => []
  | a::as => tokens a ++ [.up] ++ stream as

theorem scan_tokens (A : ℕ) (f : I → Reg n p k) (a : Formula I) (x : State t)
    (hs : s+a.size ≤ k+1) :
    scan A f (tokens a) (cursor k s,x) = (cursor k s,StoredSink.write A f a s x) := by
  induction a generalizing s x with
  | lit z =>
    simp only [tokens,scan,step,cursor_val (show s ≤ k+1 by omega),StoredSink.write]
  | leaf i =>
    simp only [tokens,scan,step,cursor_val (show s ≤ k+1 by omega),StoredSink.write]
  | node m a b ha hb =>
    rw [size] at hs
    have h : s+1 ≤ k+1 := by omega
    have hl := ha (s := s) x (by omega)
    have hr := hb (s := s+1) (StoredSink.write A f a s x) (by omega)
    simp only [tokens,scan_append,hl,scan,step,up_eq h,hr,down_eq h,cursor_val h,
      cursor_val (show s ≤ k+1 by omega),StoredSink.write]

end DyadicRank.StoredLayer
