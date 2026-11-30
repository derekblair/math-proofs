import Std
namespace EightFactors
def next (gap : Bool) (x : Nat × Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap fun f =>
    if (if gap then f != x.1 else f == x.1) then
      (List.range 2).filterMap fun c =>
        if c == f then none else some (3-f-c,x.2+(if c==0 then 1 else 0))
    else []
def bit (z : Nat) (x : Nat × Nat) : Nat := z ||| (1 <<< (6*x.1+x.2))
def move (z : Nat) (gap : Bool) : Nat :=
  (List.range 18).foldl (fun o b =>
    if z.testBit b then ((next gap (b/6,b%6)).filter (fun x => x.2 < 6)).foldl bit o else o) 0
def start : Nat := 1 ||| (1 <<< 6) ||| (1 <<< 12)
def levels : List (List Nat) := [[12417], [20867, 29059], [62085, 62343], [87951, 128911], [260757, 262047], [90047, 262079], [260757, 262079], [90047, 262079]]

def accept (q : Nat) : Bool := q.testBit 11 || q.testBit 17

theorem first : levels[0]!.contains (move start false) = true := by decide
theorem closure : (List.range 7).all (fun i => levels[i]!.all (fun q =>
    levels[i+1]!.contains (move q false) && levels[i+1]!.contains (move q true))) = true := by decide
theorem finish : levels[7]!.all accept = true := by decide

theorem walk_member (gaps : List Bool) (i q : Nat)
    (hq : q ∈ levels[i]!) (hb : i+gaps.length ≤ 7) :
    gaps.foldl move q ∈ levels[i+gaps.length]! := by
  induction gaps generalizing i q with
  | nil => simpa using hq
  | cons a as ih =>
    have hi : i < 7 := by simp only [List.length_cons] at hb; omega
    have step := (List.all_eq_true.mp ((List.all_eq_true.mp closure) i (List.mem_range.mpr hi))) q hq
    have hn : move q a ∈ levels[i+1]! := by cases a <;> simp_all
    have b' : (i+1)+as.length ≤ 7 := by simp only [List.length_cons] at hb; omega
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i+1) (move q a) hn b'

theorem all_eight_factor_schedules (gaps : List Bool) (h : gaps.length = 7) :
    accept (gaps.foldl move (move start false)) = true := by
  have hm : (move start false) ∈ levels[0]! := by decide
  have h' : 0+gaps.length ≤ 7 := by omega
  have ht := walk_member gaps 0 _ hm h'
  have ht' : gaps.foldl move (move start false) ∈ levels[7]! := by simpa [h] using ht
  exact (List.all_eq_true.mp finish) _ ht'

theorem numeric_kernel :
    (46 + 45 * 1190 + 2) * 21295 * 26 - 2 = 29675604658 ∧
    29675604658 < (2 : Nat)^35 := by decide

#print axioms all_eight_factor_schedules
#print axioms numeric_kernel
end EightFactors
