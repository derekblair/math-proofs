import URMForestEmit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin
variable {b n k m : ℕ}

/-- Extend the bus width on oversized states, so the local simulation
is total. On all visited states the scale is the bag bound b. -/
def scale (b v m : ℕ) :=
  if v ≤ 7*b+1 ∧ b+m ≤ 7*b+1 then b else b+v+m

def slotDepth (b v m : ℕ) := depth (scale b v m)

def slotPrice (b v m : ℕ) :=
  testPrice m (slotDepth b v m) +
    (compressionPrice v m (slotDepth b v m) + (projectionPrice (scale b v m) v m +
      (rankPrice v m (slotDepth b v m) + columnPrice v m (slotDepth b v m))))

def slotLimit (b : ℕ) :=
  scanLimit b + (compressionPrice (7*b+1) (6*b+1) (depth b) + (projectionPrice b (7*b+1) (6*b+1) +
    (rankPrice (7*b+1) (6*b+1) (depth b) + columnPrice (7*b+1) (6*b+1) (depth b))))

theorem scale_eq {v : ℕ} (hv : v ≤ 7*b+1) (hm : m ≤ 6*b+1) : scale b v m = b := by
  unfold scale
  exact if_pos ⟨hv,by omega⟩

theorem slot_bound {v : ℕ} (hv : v ≤ 7*b+1) (hm : m ≤ 6*b+1) :
    slotPrice b v m ≤ slotLimit b := by
  rw [slotPrice,slotDepth,scale_eq hv hm,slotLimit]
  apply Nat.add_le_add (price_le hm)
  apply Nat.add_le_add (compressionPrice_mono hv hm (depth b))
  unfold projectionPrice rankPrice columnPrice addressPrice portPrice gatherPrice belowPrice
  gcongr

theorem scale_room (b v m : ℕ) : v ≤ 7*scale b v m+1 ∧ b+m ≤ 7*scale b v m+1 := by
  unfold scale
  split
  · assumption
  · constructor <;> omega

theorem fits_word (b v m : ℕ) : b+m < 2^slotDepth b v m :=
  (scale_room b v m).2.trans_lt (capacity (scale b v m))

variable (a c : Fin b → Bool) (u : V b n k → ℕ) (w : Fin m → Weight)
    (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))

theorem fit_scale (v : ℕ) (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :
    FitsScan (scale b v m) v w :=
  ⟨(scale_room b v m).1,fun i => (h i).trans (scale_room b v m).2⟩

def slots (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :=
  let z := emitScan (bag b n k) (terminals n k a) (onBag false c) u w p old
    (fit_scale w (b+(n+k)) h) ((Nat.le_add_left m b).trans (scale_room b (b+(n+k)) m).2)
  (⟨z.value.map (URMForestLift.Reduction.Output.resize (bag_card b n k)),z.gates⟩ :
    Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem slots_eq (h : ∀ i, (ofLex (w i)).1 ≤ b+m) (hu : ∀ x, u x ≤ b+m) :
    slots a c u w p old h =
      ⟨scanSlots a c u w p old,slotPrice b (b+(n+k)) m⟩ := by
  have scan := emitScan_eq (bag b n k) (terminals n k a) (onBag false c) u w p old
    (fit_scale w (b+(n+k)) h) (fun x => (hu x).trans (scale_room b (b+(n+k)) m).2)
    ((Nat.le_add_left m b).trans (scale_room b (b+(n+k)) m).2)
  simp only [slots,scan,scanSlots,slotPrice,slotDepth]

theorem onBag_le (f : Fin b → ℕ) (hf : ∀ i, f i ≤ b+m) (x : V b n k) :
    onBag 0 f x ≤ b+m := by
  unfold onBag
  cases (embed b n k).symm x with
  | inl i => exact hf i
  | inr _ => exact Nat.zero_le _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scale_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slot_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scale_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fits_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fit_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.slots_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.onBag_le
