import URMRoomNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {L d j : ℕ} {v : Pack} {s : List Bool}

def physical : Node → ℕ
  | .next r _ x w | .reading r _ _ x w | .rewind r _ x w =>
    cells r+Spindle.footprint x+cells w
  | .output r _ x w y | .halt r _ x w y =>
    cells r+Spindle.footprint x+cells w+cells y

theorem Safe.space {x : Node} (h : Safe L d j x) : physical x ≤ j+2*L+6*d := by
  cases x with
  | next =>
    simp only [Safe] at h
    obtain ⟨rows,cap,_,stack,_⟩ := h
    have t := cap.space
    rw [physical]
    omega
  | reading =>
    simp only [Safe] at h
    have t := h.2.row.cap.space
    have u := h.2.cap
    have r := h.1
    rw [physical]
    omega
  | rewind =>
    simp only [Safe] at h
    obtain ⟨rows,cap,stack⟩ := h
    have t := cap.space
    rw [physical]
    omega
  | output | halt =>
    simp only [Safe] at h
    obtain ⟨rows,cap,stack,out,_⟩ := h
    have t := cap.space
    rw [physical]
    omega

theorem along {x y : Node} {p q : ℕ} (tr : Path x p y q) (ok : Safe L d j x) :
    Safe L d j y := by
  induction tr with
  | stop => exact ok
  | tick go _ ih => exact ih (preserve go ok)

def Bounded (L d : ℕ) (v : Pack) := Field L d v.field ∧ cells v.stack ≤ d

theorem Bounded.space (h : Bounded L d v) : size v ≤ 2*L+5*d := by
  have a := h.1.space
  have b := h.2
  unfold size
  omega

theorem beginSafe (h : Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs f : List Bool) :
    Safe L d (xs.length+f.length) (beginPick xs f v) :=
  ⟨le_rfl,h.1,ok.1,h.2,fun _ => ok.2.2.2⟩

/-- Include the selectors and the fresh output. The same bounds
hold on a pause mid-row, mid-rewind or during the final transfer. -/
theorem pick_prefix (h : Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs f : List Bool)
    {y : Node} {p : ℕ} (tr : Path (beginPick xs f v) v.work y p) :
    physical y ≤ xs.length+f.length+2*L+6*d :=
  (along tr (beginSafe h ok xs f)).space

theorem pick (h : Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs f : List Bool) :
    Bounded L d (stepped xs f v).data ∧ cells (stepped xs f v).output ≤ d := by
  have t := along (capture_path xs f v) (beginSafe h ok xs f)
  simp only [endPick,Safe] at t
  rw [stepped_eq]
  exact ⟨⟨t.2.1,t.2.2.1⟩,t.2.2.2.1⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Safe.space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.along
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Bounded.space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.beginSafe
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.pick_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.pick
