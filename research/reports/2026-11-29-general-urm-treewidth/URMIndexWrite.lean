import URMIndexProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

/-- The incoming query is already on the job loop's plain stack.
Move each bit to table scratch, inserting a one before it.
Pay a test per bit and at exhaustion, then write the inner stop. -/
def markKey : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], held, c => (false::held,c+3)
  | y::ys, held, c => markKey ys (y::true::held) (c+7)

theorem markKey_eq (key held : List Bool) (c : ℕ) :
    markKey key held c =
      ((Spool.cells key [false]).reverse ++ held,c+7*key.length+3) := by
  induction key generalizing held c with
  | nil => rfl
  | cons y ys ih =>
    simp only [markKey,ih,Spool.cells,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    congr 1 <;> omega

structure Store (w h n m : ℕ) where
  buf : Buffer w h n m
  bits : List Bool
  gates : ℕ
  cost : ℕ

/-- Move the saved prefix back onto the unread suffix. A shift
costs two transfers, two head moves and one test. -/
def rewind (s : Buffer w h n m) (held rest : List Bool) (g c : ℕ) : Store w h n m :=
  let z := TableTape.shiftBits held rest 0
  ⟨s,z.1,g,c+5*z.2+1⟩

theorem rewind_eq (s : Buffer w h n m) (held rest : List Bool) (g c : ℕ) :
    rewind s held rest g c = ⟨s,held.reverse ++ rest,g,c+5*held.length+1⟩ := by
  simp only [rewind,TableTape.shiftBits_eq,zero_add]

/-- A failed search has consumed the old table stop. Pay five
for its read, test and replacement and two for the row marker.
Operand bits arrive from fixed ports in forward order. -/
def install (s : Buffer w h n m) (x : Operand w h n m) (key held tail : List Bool)
    (g c : ℕ) : Store w h n m :=
  let a := markKey key (true::held) (c+7)
  let z := TableTape.shiftBits (record (argLayout w h n m) x) a.1 0
  rewind s z.1 (false::tail) g (a.2+2*z.2)

def miss (W q : ℕ) := 21+17*q+7*W

theorem install_eq (s : Buffer w h n m) (x : Operand w h n m) (key held tail : List Bool)
    (g c : ℕ) :
    install s x key held tail g c =
      ⟨s,held.reverse ++ tape [(key,x)] tail,g,c+5*held.length+miss (argWidth w h n m) key.length⟩ := by
  have setup : markKey key (true::held) (c+7) =
      ((label key).reverse ++ held,c+7+7*key.length+3) := by
    simp only [markKey_eq,label,List.reverse_cons,List.append_assoc,List.singleton_append]
  simp only [install,setup,TableTape.shiftBits_eq,rewind_eq,List.reverse_append,
    List.reverse_reverse,List.append_assoc,List.length_append,List.length_reverse,
    label_length,word_length,tape_cons,row,miss]
  congr 1 <;> first | rfl | omega

/-- On a hit only the old operand is replaced. Write its successor
from fixed ports in reverse order. The original query is consumed.
The caller has charged the probe and the operand read. -/
def replace (s : Buffer w h n m) (x y : Operand w h n m) (key held rest : List Bool)
    (g c : ℕ) : Store w h n m :=
  let z := appendOp s false true x y
  let out := Sequential.emit rest (record (argLayout w h n m) z.2)
  let q := TableTape.discardBits key 0
  rewind z.1 held out.1 g (c+2*out.2+3*q+1)

theorem replace_eq (s : Buffer w h n m) (x y : Operand w h n m) (key held rest : List Bool)
    (g c : ℕ) :
    replace s x y key held rest g c =
      let z := appendOp s false true x y
      ⟨z.1,held.reverse ++ (record (argLayout w h n m) z.2 ++ rest),g,
        c+2*argWidth w h n m+3*key.length+1+5*held.length+1⟩ := by
  simp only [replace,emit_spec,TableTape.discardBits_eq,rewind_eq,word_length,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.markKey_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.rewind_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.install_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.replace_eq
