import Std
namespace PalettePath

abbrev Color := Bool × Bool
def addC (x y : Color) : Color := (x.1 ^^ y.1,x.2 ^^ y.2)
def A : Color := (false,true)
def B : Color := (true,false)
def C : Color := (true,true)
def L (x : Color) : Color := (x.2,x.1)
def R (x : Color) : Color := (x.2,x.1 ^^ x.2)
def tau (x : Color) : Color := (x.1,x.1 ^^ x.2)
def carried (mode : Bool) := if mode then R else L
def off (mode : Bool) := if mode then L else R

theorem standard_axes : off false A = C ∧ carried false A = B := by decide
theorem alternate_axes : off true A = B ∧ carried true A = C := by decide
theorem tau_difference (c : Color) : addC c (tau c) = (false,c.1) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide
theorem L_linear (x y : Color) : L (addC x y) = addC (L x) (L y) := by rfl
theorem R_linear (x y : Color) : R (addC x y) = addC (R x) (R y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def haveBit (z : Nat) (f a : Nat) := z.testBit (5*f+a)

-- The next forbidden can be either other colour at an unselected fork.
def skipOnce (q : Nat) : Nat :=
  (List.range 15).foldl (fun z i =>
    if q.testBit i then (List.range 3).foldl (fun z g =>
      if g == i/5 then z else z ||| (1 <<< (5*g+i%5))) z
    else z) 0

-- Indices A=0,B=1,C=2, whose sum is 3. At a chosen full-support
-- fork the selected colour is A or B; the next forbidden is third.
def chosen (q : Nat) : Nat :=
  (List.range 15).foldl (fun z i =>
    if q.testBit i then (List.range 2).foldl (fun z d =>
      let a := i%5 + if d==0 then 1 else 0
      if d != i/5 && a < 5 then z ||| (1 <<< (5*(3-i/5-d)+a)) else z) z
    else z) 0

def move (q : Nat) (gap : Bool) : Nat := chosen (if gap then skipOnce q else q)
def levels : List (List Nat) := [[1], [1024, 2113], [65, 3072, 5250, 6339], [195, 2243, 5120, 7168, 10565, 14791, 15750], [325, 455, 6599, 15360, 15490, 22154, 31695, 32654], [975, 10581, 11215, 15311, 21504, 31711, 31744, 32134, 32670], [341, 991, 22154, 31711, 31744, 32394, 32654, 32670], [991, 10581, 11231, 21504, 31711, 31744, 32670], [341, 991, 22154, 31711, 31744, 32394, 32670], [991, 10581, 11231, 21504, 31711, 31744, 32670]]
def accept (q : Nat) : Bool := (List.range 3).any (fun f => haveBit q f 4)

theorem first_in : levels[0]!.contains 1 = true := by decide
theorem closure : (List.range 9).all (fun i => levels[i]!.all (fun q =>
    levels[i+1]!.contains (move q false) && levels[i+1]!.contains (move q true))) = true := by decide
theorem finish : levels[9]!.all accept = true := by decide

theorem walk_member (gaps : List Bool) (i q : Nat)
    (hq : q ∈ levels[i]!) (hb : i+gaps.length ≤ 9) :
    gaps.foldl move q ∈ levels[i+gaps.length]! := by
  induction gaps generalizing i q with
  | nil => simpa using hq
  | cons a as ih =>
    have hi : i < 9 := by simp only [List.length_cons] at hb; omega
    have step := (List.all_eq_true.mp ((List.all_eq_true.mp closure) i (List.mem_range.mpr hi))) q hq
    have hn : move q a ∈ levels[i+1]! := by
      cases a <;> simp_all
    have b' : (i+1)+as.length ≤ 9 := by simp only [List.length_cons] at hb; omega
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i+1) (move q a) hn b'

theorem all_gaps_accept (gaps : List Bool) (h : gaps.length = 9) :
    accept (gaps.foldl move 1) = true := by
  have hm : 1 ∈ levels[0]! := by decide
  have h' : 0+gaps.length ≤ 9 := by omega
  have ht := walk_member gaps 0 1 hm h'
  have ht' : gaps.foldl move 1 ∈ levels[9]! := by simpa [h] using ht
  exact (List.all_eq_true.mp finish) _ ht'

#print axioms tau_difference
#print axioms all_gaps_accept
end PalettePath
