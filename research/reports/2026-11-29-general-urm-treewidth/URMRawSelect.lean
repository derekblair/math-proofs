import URMRawFind

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {α : Type} {d n m : ℕ}

def resolve (base : List Bool) (f : List Bool → List Bool) : Option (List Bool) → List Bool
  | none => base
  | some x => f x

/-- Apply the socket or register conversion only once, after the
file pass. The proof also covers a short source and multi-hot masks. -/
theorem hit_eq {p : Layout α d} (loss : Lossless p)
    (offer : α → Cell n m) (base : Cell n m) (f : List Bool → List Bool)
    (ok : ∀ x, f (record p x) = record (cellLayout n m) (offer x))
    (k : ℕ) (a : Bus k) (h : Cursor) (r : ℕ) :
    resolve (record (cellLayout n m) base) f
        (gather (List.ofFn a) (marks d) h none r).hit =
      record (cellLayout n m) (sweep p offer base k a h.src).out.value := by
  induction k generalizing h r with
  | zero => rw [List.ofFn_zero] <;> rfl
  | succ k ih =>
    cases e : a 0
    · simp only [List.ofFn_succ,gather,Spindle.read_eq,field_eq,e,keep,ih,port_rest p h,
        sweep,blend_value,Bool.false_eq_true,if_false]
    · simp only [List.ofFn_succ,gather,Spindle.read_eq,field_eq,e,keep,locked,resolve,drawn loss h,ok,
        sweep,blend_value,if_true]

structure Selection where
  bits : List Bool
  file : List Bool
  timer : List Bool
  reads : ℕ

def selectWord (base : List Bool) (f : List Bool → List Bool)
    (bs u xs : List Bool) : Selection :=
  let z := loadPick bs u xs
  ⟨resolve base f z.hit,z.data.field.source.live,z.data.field.timer.live,bs.length*u.length⟩

theorem select_eq {p : Layout α d} (loss : Lossless p)
    (offer : α → Cell n m) (base : Cell n m) (f : List Bool → List Bool)
    (ok : ∀ x, f (record p x) = record (cellLayout n m) (offer x))
    (k : ℕ) (a : Bus k) (xs : List Bool) :
    selectWord (record (cellLayout n m) base) f (List.ofFn a) (marks d) xs =
      ⟨record (cellLayout n m) (sweep p offer base k a xs).out.value,
        xs,marks d,(sweep p offer base k a xs).reads⟩ := by
  obtain ⟨hit,back,timer,_⟩ := loadPick_spec k d a xs
  simp only [selectWord,hit,hit_eq loss offer base f ok,back,timer,List.length_ofFn,
    Extent.marks_length,sweep_reads]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.hit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.select_eq
