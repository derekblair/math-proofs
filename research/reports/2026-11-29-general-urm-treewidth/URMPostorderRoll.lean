import URMPostorderPins
import URMPostorderHistogram

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

open URMTreewidth Finset
variable {p t : ℕ}
abbrev Tape (p t : ℕ) := List (Socket (BitVec p) (t+1))

/-- Read down a path, accumulating sockets in reverse. Only the
current slot file is threaded through the tail calls. Joins are
outside this entry point's input grammar. -/
def roll : NiceTD (BitVec p) → Slots p t → Tape p t → Tape p t
  | .leaf,_,xs => .fixed (.inl 0) :: xs
  | .introV v c,r,xs =>
    roll c (clear r v) (.fixed (.inr (.inl (index r v))) :: xs)
  | .forgetV v c,r,xs =>
    roll c (place r v) (.fixed (.inr (.inr (.inl (gap r)))) :: xs)
  | .introE u v c,r,xs =>
    roll c r (.edge (index r u) (index r v) s(u,v) :: xs)
  | .join _ _,_,_ => []

theorem roll_eq {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    {f : BitVec p → Fin (t+1)} {r : Slots p t}
    (h : td.SubtreeValid G t) (lin : Frontier.noJoin td) (inv : Holds r td.bag f)
    (xs : Tape p t) : roll td r xs = (plan td f).emit xs := by
  induction td generalizing r f xs with
  | leaf => rfl
  | join => contradiction
  | introV v c ih =>
    have fresh : v ∉ c.bag := fun m => h.1 (NiceTD.bag_subset_allVerts c m)
    rw [roll,inv.index_eq (mem_insert_self _ _),ih h.2.2 lin (inv.clear fresh)]
    rfl
  | forgetV v c ih =>
    have child := inv.place h.1 (NiceTD.bag_card_le h.2)
    rw [roll,ih h.2 lin child,plan,inv.gap_eq]
    simp only [NiceTD.bag,restore,ite_true]
  | introE u v c ih =>
    rw [roll,inv.index_eq h.2.1,inv.index_eq h.2.2.1,ih h.2.2.2.2 lin inv]
    rfl

theorem start {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) (lin : Frontier.noJoin td) :
    roll td (blank p t) [] = sockets t td := by
  apply roll_eq h.1 lin
  simp [Holds,h.2.1,blank]

/-- Each socket fits the same layout. A fixed socket uses one
kind pin. An edge uses its endpoints and two one-hot slot vectors. -/
def socketBits (p t : ℕ) := 1+kinds (t+1)+2*(t+1)+2*p
local instance : FinEnum Bool := FinEnum.ofList [false,true] (by intro b; cases b <;> simp)
local instance : DecidableEq (Kind (t+1)) := FinEnum.decEq

def record {p t : ℕ} : Socket (BitVec p) (t+1) →
    Bool × (Kind (t+1) → Bool) × (Fin (t+1) → Bool) ×
      (Fin (t+1) → Bool) × BitVec p × BitVec p
  | .fixed k => (false,fun j => decide (k = j),fun _ => false,fun _ => false,0,0)
  | .edge i j e => (true,fun _ => false,fun u => decide (i = u),fun v => decide (j = v),
      endpointsOf e)

theorem record_inj : Function.Injective (@record p t) := by
  intro a b h
  cases a with
  | fixed k =>
    cases b with
    | edge => exact (Bool.false_ne_true (congrArg Prod.fst h)).elim
    | fixed l =>
      have eq := congrFun (congrArg (fun z => z.2.1) h) l
      change decide (k = l) = decide (l = l) at eq
      simp at eq
      rw [eq]
  | edge i j e =>
    cases b with
    | fixed => exact (Bool.false_ne_true (congrArg Prod.fst h).symm).elim
    | edge u v f =>
      have eq := congrFun (congrArg (fun z => z.2.2.1) h) u
      have er := congrFun (congrArg (fun z => z.2.2.2.1) h) v
      have es : endpointsOf e = endpointsOf f := congrArg (fun z => z.2.2.2.2) h
      have ef : e = f := (endpointsOf_eq e).symm.trans (by rw [es,endpointsOf_eq])
      change decide (i = u) = decide (u = u) at eq
      change decide (j = v) = decide (v = v) at er
      simp at eq er
      rw [eq,er,ef]

def socketLayout (p t : ℕ) : Layout (Socket (BitVec p) (t+1)) (socketBits p t) :=
  let pins := Codec.vector (t+1) Codec.flag
  let words := Codec.word p
  let tags := Codec.byIndex (kindOrder (t+1)) Codec.flag
  let full := Codec.flag.both (tags.both (pins.both (pins.both (words.both words))))
  let c := full.resize (show _ = socketBits p t by simp only [socketBits,mul_one]; omega)
  ⟨fun x => c.write (record x),fun _ => c.fixed _,c.toLayout.inj.comp record_inj⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.roll_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.record_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.socketLayout
