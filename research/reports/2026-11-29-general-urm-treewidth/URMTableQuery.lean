import URMTableScratch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon

/-- Reverse just the consumed query prefix back onto the unread part.
The pop count also counts the paired positions when scratch starts empty. -/
def restoreQuery (diff : Bool) (key saved : List Bool) : (Bool × List Bool) × ℕ :=
  let z := shiftBits saved key 0
  ((diff,z.1),z.2)

/-- The second input is the fetched body. At each common position
save the query bit and OR the XOR into a running flag. Inspect both
ends even when the flag is already set. Unequal lengths force a miss. -/
def scanQuery : List Bool → List Bool → List Bool → Bool → (Bool × List Bool) × ℕ
  | [], [], saved, diff => restoreQuery diff [] saved
  | [], _::_, saved, _ => restoreQuery true [] saved
  | x::xs, [], saved, _ => restoreQuery true (x::xs) saved
  | x::xs, y::ys, saved, diff => scanQuery xs ys (x::saved) (diff || Bool.xor x y)

theorem scanQuery_eq (key body saved : List Bool) (diff : Bool) :
    scanQuery key body saved diff =
      ((diff || (different key body).value,saved.reverse ++ key),
        saved.length + min key.length body.length) := by
  induction key generalizing body saved diff with
  | nil =>
    cases body <;> cases diff <;> simp [scanQuery,restoreQuery,shiftBits_eq,different]
  | cons x xs ih =>
    cases body with
    | nil => cases diff <;> simp [scanQuery,restoreQuery,shiftBits_eq,different]
    | cons y ys =>
      simp only [scanQuery,ih,different,Bool.or_assoc,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_cons]
      congr 1 <;> omega

/-- Two query transfers in each direction per pair. Test both ends
on every comparison step and scratch on every restore step, with
a final test in each loop. The record fetch is charged separately. -/
def testQuery (key body : List Bool) : Tally (Bool × List Bool) :=
  let z := scanQuery key body [] false
  ⟨(Bool.xor z.1.1 true,z.1.2),2*z.2+1,4*z.2,3*(z.2+1)⟩

theorem testQuery_eq (key body : List Bool) :
    let a := compareBits key body
    let m := min key.length body.length
    testQuery key body = ⟨(a.value,key),a.gates,4*m,3*(m+1)⟩ := by
  simp only [testQuery,scanQuery_eq,List.reverse_nil,List.nil_append,List.length_nil,
    zero_add,compareBits,different_cost] <;> rfl

/-- Stop the forward induction at any paired prefix. The next
state has exactly that query prefix on scratch, newest bit first. -/
theorem scanQuery_prefix (xs ys key body saved : List Bool) (diff : Bool)
    (len : xs.length = ys.length) :
    scanQuery (xs ++ key) (ys ++ body) saved diff =
      scanQuery key body (xs.reverse ++ saved) (diff || (different xs ys).value) := by
  induction xs generalizing ys saved diff with
  | nil =>
    cases ys with
    | nil => cases diff <;> rfl
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have tail : xs.length = ys.length := Nat.succ.inj len
      have step := ih (ys := ys) (saved := x::saved) (diff := diff || Bool.xor x y) tail
      simpa only [List.cons_append,scanQuery,List.reverse_cons,List.append_assoc,
        List.singleton_append,different,Bool.or_assoc] using step

/-- During the forward pass the unread suffix of the query is
untouched. A step in either direction preserves the combined size. -/
theorem query_space (key saved : List Bool) (x : Bool) :
    (x::key).length + saved.length = key.length + (x::saved).length ∧
    (shiftBits saved key 0).1.length = key.length + saved.length := by
  simp only [List.length_cons,shiftBits_eq,List.length_append,List.length_reverse]
  constructor <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.scanQuery_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.testQuery_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.scanQuery_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.query_space
