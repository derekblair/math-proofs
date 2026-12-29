import URMDirectFineEdits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
variable {α : Type}

/-- Space accounting uses a different potential from the work credit.
In particular a bit of an unpacked field costs twice a stack cell. -/
def reserveCells : State α → ℕ
  | .scan (.single _) .. => 15
  | .scan .first .. => 14
  | .scan .second .. => 15
  | .word .. => 12
  | _ => 0

def weight (s : State α) :=
  9*(unread s).length + 4*(live s).stack.length +
    8*((live s).slots.length+(live s).endpoints.length) + reserveCells s

def clocks (s : State α) :=
  (live s).outClock.length + (live s).backClock.length

theorem weight_move (f : Ports α) (s : State α) :
    weight (move f s).2 ≤ weight s ∧ clocks (move f s).2 ≤ clocks s := by
  cases s with
  | invalid | done => simp [move,weight,clocks]
  | down xs s c z =>
    match xs with
    | [] | [false] | [true] | [true,false] | false::false::_ | false::true::_ |
      true::false::_::_ | true::true::_ =>
      simp [move,weight,clocks,live,blank,unread,reserveCells] <;> omega
  | up xs s c z =>
    match s with
    | [] | [false] | [true] | [true,true] | [true,true,true] | false::false::_ |
      false::true::_ | true::false::_ | true::true::false::_ | true::true::true::_::_ =>
      simp [move,weight,clocks,live,blank,unread,reserveCells] <;> omega
  | scan h xs s c z =>
    match xs with
    | [] | false::_ | true::_ =>
      cases h <;> simp [move,nextTag,weight,clocks,live,blank,unread,reserveCells] <;> omega
  | word a xs s c d z =>
    cases c <;> cases xs <;> cases a <;>
      simp [move,weight,clocks,live,blank,unread,reserveCells] <;> omega
  | pop h xs s c d z =>
    match s with
    | [] | [true] | false::_ | true::_::_ =>
      cases h <;> simp [move,issue,weight,clocks,live,blank,unread,reserveCells] <;> omega

/-- Each tape keeps the space it used at its own largest moment. -/
def Fits (B v : ℕ) (x f : File) : Prop :=
  4*(x.stack.length+f.stack.length) ≤ B ∧
  x.outClock.length+f.outClock.length ≤ v ∧ x.backClock.length+f.backClock.length ≤ v ∧
  8*(x.slots.length+f.slots.length) ≤ B ∧ 8*(x.endpoints.length+f.endpoints.length) ≤ B

def extent (x f : File) :=
  x.stack.length+f.stack.length + (x.outClock.length+f.outClock.length) +
  (x.backClock.length+f.backClock.length) + (x.slots.length+f.slots.length) +
  (x.endpoints.length+f.endpoints.length)

theorem Fits.total {B v : ℕ} {x f : File} (h : Fits B v x f) :
    2*extent x f ≤ B + 4*v := by
  unfold extent
  unfold Fits at h
  omega

theorem live_fits {B v D : ℕ} {s : State α} (h : weight s ≤ B+9*D)
    (c : clocks s ≤ v) (tail : D ≤ (unread s).length) : Fits B v (live s) blank := by
  unfold weight at h
  unfold clocks at c
  simp only [Fits,blank,List.length_nil,add_zero]
  omega

def Shifts (x f y g : File) (p : ℕ) : Prop :=
  ∃ a b c d e, Transfer x.stack f.stack y.stack g.stack a ∧
    Transfer x.outClock f.outClock y.outClock g.outClock b ∧
    Transfer x.backClock f.backClock y.backClock g.backClock c ∧
    Transfer x.slots f.slots y.slots g.slots d ∧
    Transfer x.endpoints f.endpoints y.endpoints g.endpoints e ∧ p = a+b+c+d+e

theorem Edits.shifts {x y : File} {p : ℕ} (h : Edits x y p) (f : File) :
    ∃ g, Shifts x f y g p := by
  obtain ⟨a,b,c,d,e,s,u,v,t,n,rfl⟩ := h
  obtain ⟨i,hi⟩ := s.transfer f.stack
  obtain ⟨j,hj⟩ := u.transfer f.outClock
  obtain ⟨k,hk⟩ := v.transfer f.backClock
  obtain ⟨l,hl⟩ := t.transfer f.slots
  obtain ⟨r,hr⟩ := n.transfer f.endpoints
  exact ⟨⟨i,j,k,l,r⟩,a,b,c,d,e,hi,hj,hk,hl,hr,rfl⟩

theorem Shifts.fits {B v p : ℕ} {x f y g : File} (h : Shifts x f y g p)
    (old : Fits B v x f) (new : Fits B v y blank) : Fits B v y g := by
  obtain ⟨_,_,_,_,_,s,a,b,t,n,_⟩ := h
  simp only [Fits,blank,List.length_nil,add_zero] at old new ⊢
  rw [s.2,a.2,b.2,t.2,n.2]
  exact ⟨by omega, max_le old.2.1 new.2.1, max_le old.2.2.1 new.2.2.1, by omega, by omega⟩

theorem Shifts.grows {p : ℕ} {x f y g : File} (h : Shifts x f y g p) :
    extent x f ≤ extent y g := by
  obtain ⟨_,_,_,_,_,s,a,b,t,n,_⟩ := h
  unfold extent
  rw [s.2,a.2,b.2,t.2,n.2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.weight_move
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Fits.total
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.live_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Edits.shifts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Shifts.fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.Heads.Shifts.grows
