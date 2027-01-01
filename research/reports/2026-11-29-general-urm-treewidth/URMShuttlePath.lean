import URMShuttleCycle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

theorem Refines.trans {o : Mode} {s u v : SerialPair.State}
    (a : Refines o s u) (b : Refines o u v) : Refines o s v := by
  obtain ⟨i,p,x,eq,h⟩ := a
  obtain ⟨j,q,y,eq',h'⟩ := b
  exact ⟨i+j,p+q,x.join y,by omega,by omega⟩

theorem simulate (o : Mode) (j : ℕ) (s : SerialPair.State) :
    Refines o s (SerialPair.after o j s) := by
  induction j generalizing s with
  | zero => exact ⟨0,0,Path.nil _,(zero_add _).symm,rfl⟩
  | succ j ih => exact (cycle o s).trans (ih (SerialPair.tick o s))

def start (l r : Head) (k : List Bool) (c : Bool) : Frame := ⟨.read c,l,r,⟨[],k⟩⟩
def finish (v : Out) : Frame := ⟨.done v.carry,v.left,v.right,v.temp⟩

/-- The endpoints include all free cells and any unread right
suffix. The number of actions and their weighted sum differ. -/
theorem pair_path (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    let v := pairHeads o l r k c
    Path o (start l r k c) ((6+gates o)*l.live.length+2) v.work (finish v) := by
  have h := simulate o (2*l.live.length+2) (SerialPair.initial l r k c)
  rw [SerialPair.pair_path] at h
  obtain ⟨i,p,tr,a,b⟩ := h
  simp only [actions,SerialPair.initial,SerialPair.data,List.length_nil,mul_zero,
    add_zero,zero_add] at a b
  rw [← a,← b] at tr
  exact tr

theorem pair_charges (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    ∃ p, Path o (start l r k c) ((6+gates o)*l.live.length+2) p
      (finish (pairHeads o l r k c)) ∧
      p+2*(l.live.length-r.live.length) = pairFee o l.live.length :=
  ⟨_,pair_path o l r k c,SerialPair.pair_price o l r k c⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.Refines.trans
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.simulate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.pair_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.pair_charges
