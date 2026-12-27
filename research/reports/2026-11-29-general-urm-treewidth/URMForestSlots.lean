import URMForestEmit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin
variable {b n k m : ℕ}

/-- Extend the bus width on oversized states, so the local simulation
is total. On all visited states the scale is the bag bound b. -/
def scale (b v m : ℕ) :=
  if v ≤ 7*b+1 ∧ b+m ≤ 7*b+1 then b else b+v+m

def slotPrice (b v m : ℕ) := testPrice m (depth (scale b v m))

theorem slot_bound {v : ℕ} (hv : v ≤ 7*b+1) (hm : m ≤ 6*b+1) :
    slotPrice b v m ≤ scanLimit b := by
  have cap : b+m ≤ 7*b+1 := by omega
  rw [slotPrice,scale,if_pos (And.intro hv cap)]
  exact price_le hm

variable (a c : Fin b → Bool) (u : V b n k → ℕ) (w : Fin m → Weight)
    (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))

theorem fit_scale (v : ℕ) (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :
    FitsScan (scale b v m) v w := by
  by_cases cap : v ≤ 7*b+1 ∧ b+m ≤ 7*b+1
  · rw [scale,if_pos cap]
    exact ⟨cap.1,fun i => (h i).trans cap.2⟩
  · rw [scale,if_neg cap]
    exact ⟨by omega,fun i => (h i).trans (by omega)⟩

def slots (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :=
  let z := emitScan (bag b n k) (terminals n k a) (onBag false c) u w p old
    (fit_scale w (b+(n+k)) h)
  (⟨z.value.map (URMForestLift.Reduction.Output.resize (bag_card b n k)),z.gates⟩ :
    Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem slots_eq (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :
    slots a c u w p old h =
      ⟨scanSlots a c u w p old,slotPrice b (b+(n+k)) m⟩ := by
  simp only [slots,emitScan_eq,scanSlots,slotPrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slot_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fit_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slots_eq
