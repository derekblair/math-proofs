import URMJobLoop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns Linker Selector KeyBits.Canon
open TableTape.Tags (normalized normalized_eq)
variable {b w h n m : ℕ}

/-- Key gates are summed at emission. The bit tapes contain no
gate annotations. -/
structure Bank where
  code : Code
  keys : List Bool
  gates : ℕ

def deliver (p : Bank) (u : Payload b) (j : Linker.Task w h n m) : Bank :=
  let k := (normalized u).value
  let a := Spool.put k.value (false::p.keys) (p.code.work+4)
  ⟨pushTask j (place ⟨p.code.bits,a.2⟩),a.1,p.gates+k.gates⟩

def pairWork (u : Payload b) (j : Linker.Task w h n m) :=
  22 + 11*(render u).value.length + words j * unit w h n m

def applyPair (u : Payload b) (j : Linker.Task w h n m) (z : Output (Pool w h n m)) :
    Output (Pool w h n m) :=
  let a := perform z.value.buf j
  let k := render u
  let d := placeBits a.1 k.value a.2 z.value.rows
  ⟨d.value,z.gates+k.gates+d.gates⟩

/-- Continue with an arbitrary pending program. The two input
tests and the key stop write cost four. The key also incurs a
write and a move per bit into the plain buffer at insertion. -/
def resume (p : Bank) (z : Output (Pool w h n m)) (c : ℕ) :=
  play p.code.bits p.keys ⟨z.value,z.gates+p.gates⟩ (blank w h n m) (p.code.work+c)

theorem resume_pair (p : Bank) (u : Payload b) (j : Linker.Task w h n m)
    (z : Output (Pool w h n m)) (c : ℕ) :
    resume (deliver p u j) z c = resume p (applyPair u j z) (pairWork u j+c) := by
  simp only [resume,deliver,normalized_eq,Spool.put_eq,play_task,place]
  rw [play,if_neg (by decide : ¬ (false || false) = true)]
  simp only [Spool.turn_plain,List.reverse_reverse,List.length_reverse,List.append_nil,
    replaceBuf,applyPair,pairWork]
  congr 1 <;> first | omega | (congr 1 <;> omega)

/-- Consume a pair of streams until either is empty. No zipped
list or reverse traversal of either stream is needed. -/
def feed : List (Payload b) → List (Linker.Task w h n m) → Bank → Bank
  | u::us, j::js, p => feed us js (deliver p u j)
  | _, _, p => p

def work : List (Payload b) → List (Linker.Task w h n m) → ℕ
  | u::us, j::js => pairWork u j + work us js
  | _, _ => 0

theorem resume_feed (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (p : Bank) (s : Buffer w h n m) (c : ℕ) :
    resume (feed us js p) ⟨⟨s,[]⟩,0⟩ c =
      resume p (Linker.node s us js) (work us js + c) := by
  induction us generalizing js p with
  | nil => cases js <;> simp only [feed,work,zero_add] <;> rfl
  | cons u us ih =>
    cases js with
    | nil => simp only [feed,work,zero_add] <;> rfl
    | cons j js =>
      rw [feed,ih,resume_pair,work,add_assoc]
      rfl

def gather (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :=
  resume (feed us js ⟨⟨[false],2⟩,[],0⟩) ⟨⟨s,[]⟩,0⟩ 2

theorem gather_eq (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :
    gather s us js = ⟨Linker.node s us js,work us js + 7⟩ := by
  rw [gather,resume_feed]
  simp only [resume,play,add_zero]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.resume_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.resume_feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.gather_eq
