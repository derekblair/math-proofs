import URMFrameReader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
theorem header_le (save : Bool) (xs s t : List Bool) (p : ℕ) :
    (header save xs s t p).1.rest.length ≤ xs.length := by
  induction xs generalizing s t p with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | false => exact Nat.le_succ _
    | true =>
      cases save
      · exact (ih (true::s) t (p+5)).trans (Nat.le_succ _)
      · exact (ih (true::s) (true::t) (p+7)).trans (Nat.le_succ _)

theorem capture_le (clock xs s : List Bool) (p : ℕ) :
    (capture clock xs s p).rest.length ≤ xs.length := by
  induction clock generalizing xs s p with
  | nil => exact le_rfl
  | cons m clock ih =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs => exact (ih xs (x::s) (p+7)).trans (Nat.le_succ _)

/-- A marker suffices for progress even on an incomplete row. -/
theorem read_shorter (bs xs : List Bool) :
    (read bs xs).rest.length < (true::xs).length := by
  let z := capacityTapes bs
  let a := (header false xs [] [] z.cost).1
  let y := header true a.rest a.rev [] a.cost
  let s := masks z.first ⟨z.second,[],y.1.cost⟩
  let t := edges y.2 s
  exact Nat.lt_succ_of_le ((capture_le t.second y.1.rest y.1.rev (discard t.first t.cost)).trans
    ((header_le true a.rest a.rev [] a.cost).trans (header_le false xs [] [] z.cost)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.header_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.capture_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.read_shorter
