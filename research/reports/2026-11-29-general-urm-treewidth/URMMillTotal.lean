import URMMillObserve
import URMStorageUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)
open Memory.Frame (marks)

variable {n m : ℕ}

/-- A sum over the actual deck transitions, independent of the
physical contents of the bank and instruction tape. The terminal
pin performs no core operation. -/
def observe : List Bool → Deck → ℕ
  | [], _ => 0
  | _::bs, u => atDeck u+observe bs (stepDeck u)

theorem observe_eq {j : ℕ} {u : Deck} {s : HeadTape.Stage}
    (ok : Fits u n m j s) (bs : List Bool) :
    observe bs u = bs.length*coreCost n m := by
  induction bs generalizing j u s with
  | nil => simp only [observe,List.length_nil,zero_mul]
  | cons b bs ih =>
    have tail := ih (j:=j+1) (u:=stepDeck u) (s:=HeadTape.cycle n m j s) (stepDeck_spec ok).1
    rw [observe,deck_cost ok,tail,List.length_cons,Nat.succ_mul,add_comm]

def onPlay (k : Kit) (t b : List Bool) :=
  observe k.steps (startDeck k t b)

theorem play_cost (n m r : ℕ) (t b : List Bool) :
    onPlay (kit n m r) t b = r*coreCost n m := by
  have h := observe_eq (startDeck_spec n m t b).1 (marks r)
  rw [Extent.marks_length] at h
  exact h

def sessionCost (n g : ℕ) (s : Dense.Streams m) :=
  if (HeadTape.screen g s.input false).1 then 0 else (m+1)*s.steps*coreCost n m

/-- Bank contents may vary arbitrarily from one solve to the next.
Only the passed guard and number of calls enter the result. -/
theorem session_sum (n g : ℕ) (s : Dense.Streams m) (banks : List (List Bool))
    (count : banks.length = if (HeadTape.screen g s.input false).1 then 0 else m+1) :
    (banks.map (onPlay (kit n m s.steps) s.tape)).sum = sessionCost n g s := by
  have h (xs : List (List Bool)) :
      (xs.map (onPlay (kit n m s.steps) s.tape)).sum = xs.length*(s.steps*coreCost n m) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,play_cost,ih,List.length_cons,Nat.succ_mul,add_comm]
  rw [h,count,sessionCost]
  split <;> simp only [zero_mul,mul_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.observe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.play_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.session_sum
