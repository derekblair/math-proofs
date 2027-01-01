import URMPostorderCodec
import URMPostorderRoute
import URMPostorderFactory

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
namespace Codec
variable {α : Type} {n : ℕ}

def series (a : Codec α n) (xs : List α) := xs.flatMap a.write

def parse (a : Codec α n) : ℕ → List Bool → Option (List α × List Bool)
  | 0, xs => some ([],xs)
  | k+1, xs => (a.read xs).bind fun p =>
    (parse a k p.2).map fun q => (p.1 :: q.1,q.2)

theorem series_length (a : Codec α n) (xs : List α) :
    (a.series xs).length = xs.length * n := by
  induction xs with
  | nil => simp [series]
  | cons x xs ih =>
    unfold series at *
    rw [List.flatMap_cons,List.length_append,a.fixed,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem parse_series (a : Codec α n) (xs : List α) (tail : List Bool) :
    a.parse xs.length (a.series xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold series at *
    simp only [List.length_cons,parse,List.flatMap_cons,List.append_assoc,a.roundtrip,
      Option.bind_some,ih,Option.map_some]

end Codec
open URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec

def payloadBits (b d w : ℕ) := w+1 + (coeffBits b d+1)*(d+1)

def payloadCodec (b d w : ℕ) : Codec (Payload b d w) (payloadBits b d w) :=
  (word (w+1)).both ((vector (d+1) (word (coeffBits b d+1))).resize (mul_comm _ _))

def cellCodec (b d w : ℕ) : Codec (Slot b d w) (rowBits b d w) :=
  optional ((word (stateBits b)).both (payloadCodec b d w))

def bankCodec (b d w : ℕ) : Codec (Image b d w) (bankBits b d w) :=
  (flag.both flag).both (addressed (stateBits b) (addressed (stateBits b)
    (vector (branches b) (cellCodec b d w))))

def header (b d w : ℕ) :
    Codec (Address b × Library b d w) (stateBits b + kinds b * bankBits b d w) :=
  (word (stateBits b)).both (byIndex (kindOrder b) (bankCodec b d w))

def commandCodec (b w : ℕ) : Codec (Command b w) (cmdBits b w) :=
  ((byIndex (kindOrder b) flag).both (flag.both (word (w+1)))).resize (by unfold cmdBits; omega)

def recordBits (p w : ℕ) := 2*p + (w+3)

def recordCodec (p w : ℕ) : Codec (GraphRecord p w) (recordBits p w) :=
  (((word p).both (word p)).both (flag.both (flag.both (word (w+1))))).resize
    (by unfold recordBits; omega)

variable {b d w : ℕ}

def writeProgram (z : Address b × Library b d w) (xs : List (Command b w)) :=
  (header b d w).write z ++ (commandCodec b w).series xs

/-- Read the query and library once, then consume exactly d commands.
Transport failure lives outside the possible absence of an answer. -/
def boot (b d w : ℕ) (bits : List Bool) : Option (Result b d w × List Bool) :=
  ((header b d w).read bits).bind fun p =>
    ((commandCodec b w).parse d p.2).map fun q => (drive p.1.2 p.1.1 q.1 [],q.2)

theorem program_length (z : Address b × Library b d w) (xs : List (Command b w))
    (h : xs.length = d) : (writeProgram z xs).length = resident b d w := by
  rw [writeProgram,List.length_append,Codec.fixed,series_length,h]
  rfl

theorem boot_write (z : Address b × Library b d w) (xs : List (Command b w))
    (h : xs.length = d) (tail : List Bool) :
    boot b d w (writeProgram z xs ++ tail) = some (drive z.2 z.1 xs [],tail) := by
  simp only [boot,writeProgram,List.append_assoc,Codec.roundtrip,Option.bind_some]
  rw [show (commandCodec b w).parse d ((commandCodec b w).series xs ++ tail) =
    some (xs,tail) by rw [← h,parse_series]]
  rfl

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.series_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec.parse_series
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.payloadCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cellCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.bankCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.commandCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.recordCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.program_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.boot_write
