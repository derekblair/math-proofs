import Lean.Elab.Tactic.Omega

namespace PetersenShortCatalogue

/-- The five local states of a length-jump strip column. -/
inductive Choice where
  | noSpoke | spokeLeft | spokeRight
  deriving DecidableEq

/-- Fixed outer incoming/outgoing bits, after enforcing both vertex degrees. -/
def choices : Bool → Bool → List Choice
  | false,false => []
  | false,true => [.spokeLeft,.spokeRight]
  | true,false => [.spokeLeft,.spokeRight]
  | true,true => [.noSpoke]

/-- Number of records ending at each outer bit, with both starting bits free. -/
def frontier : Nat → Nat × Nat
  | 0 => (1,1)
  | k+1 => (2*(frontier k).2,2*(frontier k).1+(frontier k).2)

def count (k : Nat) : Nat :=
  (frontier k).1+(frontier k).2

private def extend (ps : List (List Choice)) (cs : List Choice) : List (List Choice) :=
  ps.flatMap (fun p => cs.map (·::p))

private theorem length_extend (ps : List (List Choice)) (cs : List Choice) :
    (extend ps cs).length=ps.length*cs.length := by
  induction ps with
  | nil => simp [extend]
  | cons p ps ih =>
    change ((cs.map (·::p))++extend ps cs).length=(ps.length+1)*cs.length
    simp [ih,Nat.add_mul,Nat.add_comm]

/-- Literal transition words read backwards. The two terminal outer bits label distinct forms of these words. -/
def transcripts : Nat → Bool → List (List Choice)
  | 0,_ => [[]]
  | k+1,b => extend (transcripts k false) (choices false b) ++
             extend (transcripts k true) (choices true b)

theorem counts_exact (k : Nat) :
    (transcripts k false).length=(frontier k).1 ∧
    (transcripts k true).length=(frontier k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hf,ht⟩ := ih
    simp [transcripts,choices,frontier,length_extend,hf,ht,Nat.mul_comm]

theorem catalogue_card (k : Nat) :
    ((transcripts k false)++transcripts k true).length=count k := by
  rw [List.length_append,(counts_exact k).1,(counts_exact k).2]
  rfl

theorem choice_matrix :
    (choices false false).length=0 ∧ (choices false true).length=2 ∧
    (choices true false).length=2 ∧ (choices true true).length=1 := by decide

theorem recurrence (k : Nat) :
    count (k+2)=count (k+1)+4*count k := by
  simp only [count,frontier]
  omega

theorem checks :
    count 0=2 ∧ count 1=5 ∧ count 5=217 ∧ count 6=557 ∧
    count 7=1425 ∧ count 8=3653 ∧ count 9=9353 ∧ count 10=23965 := by decide

#print axioms catalogue_card
#print axioms recurrence
#print axioms checks
end PetersenShortCatalogue
