import URMMillCore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

/-- During the forward pass the temporary head needs space for
its current live bits and all unread left bits. It can overwrite
stale cells from any previous pass, irrespective of their values. -/
def scratch : SerialPair.State → ℕ
  | .read x => max (cells x.temp) (x.temp.live.length+x.left.live.length)
  | .deliver x | .done x => cells x.temp

theorem scratch_tick (o : Mode) (s : SerialPair.State) :
    scratch (SerialPair.tick o s) = scratch s := by
  cases s with
  | done => rfl
  | read x =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := x
    cases l <;> simp only [scratch,SerialPair.tick,getBit,cells,putBit,
      List.length_tail,List.length_cons,List.length_nil] <;> omega
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t <;> simp only [scratch,SerialPair.tick,getBit,cells,List.length_cons] <;> omega

theorem scratch_after (o : Mode) (s : SerialPair.State) (j : ℕ) :
    scratch (SerialPair.after o j s) = scratch s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [SerialPair.after,ih,scratch_tick]

theorem scratch_end (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    (pairHeads o l r k c).temp.free.length = max k.length l.live.length := by
  have h := scratch_after o (SerialPair.initial l r k c) (2*l.live.length+2)
  rw [SerialPair.pair_path] at h
  let z := feed o l r ⟨[],k⟩ c
  have idle : (pairHeads o l r k c).temp.live = [] := (Spindle.turn_eq z.temp z.left).1
  simpa only [scratch,cells,idle,SerialPair.initial,List.length_nil,zero_add] using h

/-- The original left head has room for all pending writes.
Every physical head here includes its free side. -/
def occupied (x : Out) :=
  max (cells x.left) (x.left.live.length+x.temp.live.length)+cells x.right

theorem occupied_tick (o : Mode) (s : SerialPair.State) :
    occupied (SerialPair.data (SerialPair.tick o s)) = occupied (SerialPair.data s) := by
  cases s with
  | done => rfl
  | read x =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := x
    have right := (Spindle.popZero_spec r).2.2.2
    cases l <;> simp only [occupied,SerialPair.data,SerialPair.tick,getBit,cells,putBit,
      List.length_cons] at right ⊢ <;> omega
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t <;> simp only [occupied,SerialPair.data,SerialPair.tick,getBit,cells,putBit,
      List.length_tail,List.length_cons] <;> omega

theorem occupied_after (o : Mode) (s : SerialPair.State) (j : ℕ) :
    occupied (SerialPair.data (SerialPair.after o j s)) = occupied (SerialPair.data s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [SerialPair.after,ih,occupied_tick]

theorem room (o : Mode) (l r : Head) (k : List Bool) (c : Bool) (j : ℕ) :
    SerialPair.space (SerialPair.data (SerialPair.after o j (SerialPair.initial l r k c))) ≤
      cells l+cells r+max k.length l.live.length := by
  have bound (s : SerialPair.State) :
      SerialPair.space (SerialPair.data s) ≤ occupied (SerialPair.data s)+scratch s := by
    cases s <;> simp only [SerialPair.space,occupied,SerialPair.data,scratch] <;> omega
  refine (bound _).trans ?_
  rw [occupied_after,scratch_after]
  simp only [occupied,SerialPair.initial,SerialPair.data,scratch,cells,List.length_nil]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.scratch_tick
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.scratch_after
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.scratch_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.occupied_tick
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.occupied_after
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.room
