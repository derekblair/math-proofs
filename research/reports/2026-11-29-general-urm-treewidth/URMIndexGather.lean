import URMIndexLoop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker KeyBits.Canon
open JobTape (feed deliver applyPair pairWork work)
variable {b w h n m : ℕ}

/-- Start the continuation with a specified table and arbitrary
bits under its stop. The lists here occur only in the invariant. -/
def resume (p : JobTape.Bank) (z : Output (Pool w h n m)) (tail : List Bool) (c d : ℕ) :=
  run p.code.bits p.keys ⟨z.value.buf,tape z.value.rows tail,z.gates+p.gates,d⟩
    (JobTape.blank w h n m) (p.code.work+c)

theorem resume_pair (p : JobTape.Bank) (u : Payload b) (j : Linker.Task w h n m)
    (z : Output (Pool w h n m)) (tail : List Bool) (c d : ℕ) :
    resume (deliver p u j) z tail c d =
      resume p (applyPair u j z) tail (pairWork u j+c)
        (d+price (render u).value z.value.rows) := by
  simp only [resume,deliver,TableTape.Tags.normalized_eq,Spool.put_eq,run_task,JobTape.place]
  rw [run,if_neg (by decide : ¬ (false || false) = true)]
  simp only [Spool.turn_plain,List.reverse_reverse,List.length_reverse,List.append_nil,
    update,search_tape,List.reverse_nil,List.nil_append,List.length_nil,applyPair,pairWork]
  congr 1 <;> first | omega | (congr 1 <;> omega)

/-- The reference uses the suffix of the paired prefix at each
insertion. This observes the order of equal-key competitions. -/
def prices (s : Buffer w h n m) : List (Payload b) → List (Linker.Task w h n m) → ℕ
  | u::us, _::js =>
    prices s us js + price (render u).value (Linker.node s us js).value.rows
  | _, _ => 0

theorem resume_feed (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (p : JobTape.Bank) (s : Buffer w h n m) (tail : List Bool) (c d : ℕ) :
    resume (feed us js p) ⟨⟨s,[]⟩,0⟩ tail c d =
      resume p (Linker.node s us js) tail (work us js+c) (d+prices s us js) := by
  induction us generalizing js p with
  | nil => cases js <;> simp only [feed,work,prices,zero_add,add_zero] <;> rfl
  | cons u us ih =>
    cases js with
    | nil => simp only [feed,work,prices,zero_add,add_zero] <;> rfl
    | cons j js =>
      rw [feed,ih,resume_pair,work,prices]
      simp only [add_assoc] <;> rfl

def gather (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (tail : List Bool) :=
  let p := feed us js ⟨⟨[false],2⟩,[],0⟩
  run p.code.bits p.keys ⟨s,false::tail,p.gates,2⟩ (JobTape.blank w h n m) (p.code.work+2)

def cost (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :=
  2+prices s us js+drainCost (Linker.node s us js).value.rows

theorem gather_eq (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (tail : List Bool) :
    gather s us js tail = ⟨JobTape.gather s us js,tail,cost s us js⟩ := by
  have start : gather s us js tail =
      resume (feed us js ⟨⟨[false],2⟩,[],0⟩) ⟨⟨s,[]⟩,0⟩ tail 2 2 := by
    simp only [gather,resume,zero_add,tape]
  have count : 2+(work us js+2)+3 = work us js+7 := by omega
  rw [start,resume_feed,JobTape.gather_eq]
  simp only [resume,run,release,drain_tape,add_zero,count,cost] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.resume_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.resume_feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.gather_eq
