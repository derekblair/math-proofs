import URMSieveLoopSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

/-- The destination starts blank. Every pushed bit is still
live when the transfer finishes. -/
theorem fresh (f : Bool → Bool → Bool) (s : Head) (l r : List Bool) :
    (Spindle.forkHeads f s [] l r).made.free = [] := by
  let a := Spindle.fan f s ⟨[],l⟩ ⟨[],r⟩
  obtain ⟨_,live,_,_,cap⟩ := Spindle.turn_eq a.right ⟨[],[]⟩
  change (Spindle.turn a.right ⟨[],[]⟩).dst.free = []
  simp only [cells,live,List.append_nil,List.length_reverse,List.length_nil] at cap
  apply List.length_eq_zero_iff.mp
  omega

/-- The selector supplies the width and remains available on its
own head. The forward scan needs no second copy of the selectors. -/
def seedHeads (s : Head) : Head × Head × ℕ :=
  let v := Spindle.ForkStep.execute .zero s [] [] []
  (v.kept,v.made,v.work)

theorem seedHeads_eq {d : ℕ} (k : Bus d) (f : List Bool) :
    seedHeads ⟨List.ofFn k,f⟩ = (⟨List.ofFn k,f⟩,⟨List.ofFn (zero d),[]⟩,forkFee d) := by
  let s : Head := ⟨List.ofFn k,f⟩
  let v := Spindle.forkHeads (fun _ _ => false) s [] [] []
  have projected : Spindle.projectFork v =
      ⟨List.ofFn k,List.ofFn (zero d),forkFee d⟩ :=
    (Spindle.fork_project (fun _ _ => false) s [] [] []).trans (zero_fork k)
  have kept : v.kept = s := (Spindle.forkHeads_spec (fun _ _ => false) s [] [] []).1
  have bits : v.made.live = List.ofFn (zero d) := congrArg Copies.made projected
  have free : v.made.free = [] := fresh (fun _ _ => false) s [] []
  have made : v.made = ⟨List.ofFn (zero d),[]⟩ := congrArg₂ Head.mk bits free
  have paid : v.work = forkFee d := congrArg Copies.extra projected
  rw [seedHeads,Spindle.ForkStep.execute_zero]
  change (v.kept,v.made,v.work) = _
  rw [kept,made,paid]

def tallyBits (ks xs : List Bool) : Head × ℕ :=
  let a := seedHeads ⟨ks,[]⟩
  Loop.read a.1 ⟨a.2.1,⟨xs,[]⟩,[],a.2.2⟩

def tallyCost (d : ℕ) := 21*d*d+23*d+4

theorem tallyBits_eq {m : ℕ} (k : Bus (m+1)) (x : Bus (width m)) :
    tallyBits (List.ofFn k) (List.ofFn x) =
      (⟨List.ofFn (accumulate (m+1) (paddedBits k) (fields m x) (m+1)).value,[]⟩,
        tallyCost (m+1)) := by
  obtain ⟨_,_,eq⟩ := readFields_eq k x [] [] [] [] [] (forkFee (m+1))
  rw [List.append_nil] at eq
  simp only [tallyBits,seedHeads_eq,Loop.read_eq,eq]
  unfold tallyCost forkFee
  congr 1 <;> ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.fresh
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.seedHeads_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.tallyBits_eq
