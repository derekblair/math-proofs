import Init
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace CirculantEdgeParity

theorem second_color_even (red blue order : Nat)
    (h : red + blue = order) (hr : red % 2 = 0) (ho : order % 2 = 0) :
    blue % 2 = 0 := by omega

theorem adjacent_crossing_parities (layers b left right : Nat)
    (h : 2 * layers = 2 * b + left + right) :
    left % 2 = right % 2 := by omega

theorem blue_is_half_crossing_boundary (layers b leftHalf rightHalf : Nat)
    (h : 2 * layers = 2 * b + 2 * leftHalf + 2 * rightHalf)
    (he : layers % 2 = 0) :
    b % 2 = (leftHalf + rightHalf) % 2 := by omega

def n : Nat := 16
def k : Nat := 4
def nbr (v : Nat) : List (Nat × Nat) :=
  let p := (v+n-1)%n
  let q := (v+n-k)%n
  [((v+1)%n,v), (p,p), ((v+k)%n,n+v), (q,n+q)]

def marks (e : Nat) : Nat :=
  if e == 0 then 1 else if e == n then 2 else if e == 2 then 4 else 0
def blueSupport (e : Nat) : Nat := if e < n then 0 else 1 <<< ((e-n)%4)
def base : Nat := 281474976710656
def addTerminal (mask support : Nat) : Nat :=
  1 + (if mask.testBit 0 then base else 0)
    + (if mask.testBit 1 then base^2 else 0)
    + (if mask.testBit 0 && mask.testBit 2 then base^3 else 0)
    + (if support == 7 then base^4 else 0)
    + (if support == 7 && mask.testBit 1 then base^5 else 0)

def walk (first curr seen mask support : Nat) : Nat → Nat
  | 0 => if first < curr then
          (nbr curr).foldl (fun a (u,e) =>
            if u == 0 then a + addTerminal (mask ||| marks e) (support ||| blueSupport e) else a) 0
         else 0
  | fuel+1 => (nbr curr).foldl (fun a (v,e) =>
      if seen.testBit v then a else
        a + walk (if first == n then v else first) v (seen ||| (1 <<< v))
          (mask ||| marks e) (support ||| blueSupport e) fuel) 0

/-- Each directed start-at-zero walk contributes less than base in any digit.
    The exhaustive path count never exceeds 15!, so each digit is exact. -/
theorem counts :
    walk n 0 1 0 0 (n-1) =
      649 + 351*base + 298*base^2 + 194*base^3 + 16*base^4 + 5*base^5 := by decide

#print axioms second_color_even
#print axioms adjacent_crossing_parities
#print axioms blue_is_half_crossing_boundary
#print axioms counts
end CirculantEdgeParity

namespace MatchingParity

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem fib_period_three (n : Nat) : fib (n+3) % 2 = fib n % 2 := by
  have h : fib (n+3) = fib n + 2 * fib (n+1) := by
    change fib (n+1) + (fib n + fib (n+1)) = _
    omega
  rw [h]
  omega

theorem fib_even_iff_three (n : Nat) : fib n % 2 = 0 ↔ n % 3 = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 3
    · have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases h with rfl | rfl | rfl <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
      rw [fib_period_three, ih m (by omega)]
      omega

#print axioms fib_period_three
#print axioms fib_even_iff_three
end MatchingParity
