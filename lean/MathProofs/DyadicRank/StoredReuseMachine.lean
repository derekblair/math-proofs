import MathProofs.DyadicRank.StoredBitBack

/-! The stable-address machine of Section 632. One packed bank contains
links, literal tags, operands, values and adjoints. Neither pass takes a
command list. The two counters measure word reads and writes. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream (get set field pullAt)
open StoredBit (weight)

structure Run where
  bank : Bank
  next : ℕ
  prev : ℕ
  reads : ℕ
  writes : ℕ

def compute (q w : ℕ) (b : Bank) (x y c : ℕ) : ZMod q :=
  if x = 0 then c else
    match StoredBit.Stream.decode q c with
    | none => field q w b x * field q w b y
    | some a => field q w b x + a * field q w b y

def rise (q w : ℕ) (s : Run) : Run :=
  let b := s.bank
  let j := s.next
  let x := get w b (j-3)
  let y := get w b (j-2)
  let c := get w b (j-1)
  let v := compute q w b x y c
  let a := set w (set w (set w b (j-4) s.prev) j v.val) (j+1) 0
  ⟨a, get w b (j-4), j, s.reads + (if x = 0 then 4 else 6), s.writes + 3⟩

def fall (q w : ℕ) (s : Run) : Run :=
  let b := s.bank
  let j := s.next
  let x := get w b (j-3)
  let prev := get w b (j-4)
  if x = 0 then
    ⟨set w b (j-4) s.prev, prev, j, s.reads + 2, s.writes + 1⟩
  else
    let y := get w b (j-2)
    let c := get w b (j-1)
    let a := pullAt q w b j x y c
    ⟨set w a (j-4) s.prev, prev, j, s.reads + 7 + 2 * weight (StoredBit.Stream.decode q c), s.writes + 3⟩

def forward (q w : ℕ) : ℕ → Run → Run
  | 0, s => s
  | n+1, s => rise q w (forward q w n s)

def reverseRun (q w : ℕ) : ℕ → Run → Run
  | 0, s => s
  | n+1, s => reverseRun q w n (fall q w s)

def play (q w count first k : ℕ) (b : Bank) : ZMod q × Run :=
  let s := forward q w count ⟨b,first,0,0,0⟩
  let a := set w s.bank (k+1) (1 : ZMod q).val
  (field q w s.bank k, reverseRun q w count ⟨a,s.prev,0,s.reads+1,s.writes+1⟩)

end DyadicRank.StoredReuse.Machine
