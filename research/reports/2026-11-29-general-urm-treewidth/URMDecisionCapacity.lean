import URMDecisionTick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

namespace SerialPair
open Spindle (cells)

/-- The left head has room for every pending output. Reserve
one scratch cell for each unread left bit. -/
def space (v : Out) := cells v.left+cells v.right+cells v.temp

def credit (x : Out) :=
  max (cells x.left) (x.left.live.length+x.temp.live.length)+cells x.right+cells x.temp

def potential : State → ℕ
  | .read x => credit x+x.left.live.length
  | .deliver x => credit x
  | .done x => credit x

theorem space_le (s : State) : space (data s) ≤ potential s := by
  cases s <;> simp only [space,data,potential,credit] <;> omega

theorem tick_space (o : Mode) (s : State) :
    potential (tick o s) ≤ potential s := by
  cases s with
  | done => exact le_rfl
  | read x =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := x
    have h := (Spindle.popZero_spec r).2.2.2
    cases l <;> simp only [tick,getBit,potential,credit,cells,putBit,List.length_cons,
      List.length_tail,List.length_nil] at h ⊢ <;> omega
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t <;> simp only [tick,getBit,potential,credit,cells,putBit,List.length_cons,
      List.length_tail,List.length_nil] <;> omega

theorem after_space (o : Mode) (j : ℕ) (s : State) :
    potential (after o j s) ≤ potential s := by
  induction j generalizing s with
  | zero => exact le_rfl
  | succ j ih => exact (ih (tick o s)).trans (tick_space o s)

def initial (l r : Head) (k : List Bool) (c : Bool) : State :=
  .read ⟨l,r,⟨[],k⟩,c,0⟩

theorem prefix_space (o : Mode) (l r : Head) (k : List Bool) (c : Bool) (j : ℕ) :
    space (data (after o j (initial l r k c))) ≤ cells l+cells r+k.length+l.live.length := by
  refine (space_le _).trans ((after_space o j _).trans ?_)
  simp only [initial,potential,credit,cells,List.length_nil]
  omega

end SerialPair

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.space_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.tick_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.after_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.prefix_space
