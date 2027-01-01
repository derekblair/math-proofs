import URMIndexFormat

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open TableTape KeyBits KeyBits.Canon

structure Visit where
  hit : Bool
  key : List Bool
  rest : List Bool
  held : List Bool
  gates : ℕ
  work : ℕ

/-- The leading one has been saved. Charge a read, a write and
both moves per marked bit. The query prefix moves out and back.
The table rewind is paid later. -/
def closeKey (s held : List Bool) (u : ℕ) (a : (Bool × List Bool) × ℕ) : Visit :=
  ⟨Bool.xor a.1.1 true,a.1.2,s,held,2*a.2+1,
    4*(2*u+2)+8*a.2+(2*u+a.2+5)⟩

/-- Neither the consumed length nor the paired count controls the
scan. Even after a mismatch each table bit moves once to scratch.
At the zero marker, test for a query suffix and restore the query. -/
def readKey : List Bool → List Bool → List Bool → List Bool → Bool → ℕ → Visit
  | true::y::s, [], saved, held, _, u =>
    readKey s [] saved (y::true::held) true (u+1)
  | true::y::s, x::xs, saved, held, d, u =>
    readKey s xs (x::saved) (y::true::held) (d || Bool.xor x y) (u+1)
  | false::s, key, saved, held, d, u =>
    closeKey s (false::held) u (scanQuery key [] saved d)
  | _, key, saved, held, d, u => closeKey [] held u (scanQuery key [] saved d)

theorem readKey_le (n : ℕ) (s key saved held : List Bool) (d : Bool) (u : ℕ)
    (le : s.length ≤ n) : (readKey s key saved held d u).rest.length ≤ n := by
  induction n generalizing s key saved held d u with
  | zero =>
    cases s with
    | nil => exact le_rfl
    | cons x xs => simp at le
  | succ n ih =>
    cases s with
    | nil => exact Nat.zero_le _
    | cons a s =>
      cases a with
      | false => exact (Nat.le_succ s.length).trans le
      | true =>
        cases s with
        | nil => exact Nat.zero_le _
        | cons y ys =>
          have small : ys.length ≤ n := by simp only [List.length_cons] at le; omega
          cases key with
          | nil => exact (ih ys [] saved (y::true::held) true (u+1) small).trans (Nat.le_succ n)
          | cons x xs =>
            exact (ih ys xs (x::saved) (y::true::held) (d || Bool.xor x y) (u+1) small).trans
              (Nat.le_succ n)

theorem empty_scan (ys saved : List Bool) :
    scanQuery [] ys saved true = restoreQuery true [] saved := by
  cases ys <;> rfl

theorem readKey_cells (ys s key saved held : List Bool) (d : Bool) (u : ℕ) :
    readKey (Spool.cells ys (false::s)) key saved held d u =
      closeKey s ((Spool.cells ys [false]).reverse ++ held) (u+ys.length)
        (scanQuery key ys saved d) := by
  induction ys generalizing key saved held d u with
  | nil => rfl
  | cons y ys ih =>
    have len : u+1+ys.length = u+(ys.length+1) := by omega
    cases key <;>
      simp only [Spool.cells,readKey,ih,List.reverse_cons,List.append_assoc,
        List.singleton_append,List.length_cons,len,scanQuery,empty_scan]

def probe (s key held : List Bool) := readKey s key [] (true::held) false 0

def forward (q u : ℕ) := 4*(2*u+2)+8*min q u+(2*u+min q u+5)

theorem probe_eq (ys s key held : List Bool) :
    probe (Spool.cells ys (false::s)) key held =
      ⟨(compareBits key ys).value,key,s,(label ys).reverse ++ held,
        (compareBits key ys).gates,forward key.length ys.length⟩ := by
  simp only [probe,readKey_cells,closeKey,scanQuery_eq,label,compareBits,different_cost,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append,
    List.length_nil,zero_add,forward] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.readKey_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.empty_scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.readKey_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.probe_eq
