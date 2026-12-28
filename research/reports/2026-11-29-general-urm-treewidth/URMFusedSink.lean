import URMStreamMarkDevice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Marks Marks.Head Sequential
variable {α σ τ ρ : Type} {f : Marks.Field α} {d : Marks.Head.Device f}

def replace (g : α → σ) (v : Tally (Readout α)) : Tally (Readout σ) :=
  ⟨⟨g v.value.value,v.value.rest,v.value.reads⟩,v.gates,v.traffic,v.control⟩

def update (g : α → σ) (a : Marks.Head.Trip α) : Marks.Head.Trip σ :=
  ⟨replace g a.result,a.left,a.right,a.moves⟩

/-- The reader returns an accumulator instead of a decoded field.
The simulation includes dirty scratch and every counter. -/
structure Sink (d : Marks.Head.Device f) (σ : Type) where
  send : σ → α → σ
  run : σ → List Bool → List Bool → List Bool → Marks.Head.Trip σ
  agrees : ∀ a l r s, run a l r s = update (send a) (d.run l r s)

/-- Only used on a single payload or seed. -/
def atom (d : Marks.Head.Device f) (send : σ → α → σ) : Sink d σ where
  send := send
  run a l r s := update (send a) (d.run l r s)
  agrees _ _ _ _ := rfl

/-- Set up ports once per group. The context survives the group
and may also contain a stream suffix or a reversal stack. -/
def frame (enter : σ → ρ) (beginAt : ρ → τ) (body : ρ → Sink d τ)
    (leave : ρ → τ → σ) : Sink d σ where
  send a x :=
    let p := enter a
    leave p ((body p).send (beginAt p) x)
  run a l r s :=
    let p := enter a
    update (leave p) ((body p).run (beginAt p) l r s)
  agrees a l r s := by
    simp only [Sink.agrees,update,replace]

def drive (k : Sink d σ) (a : σ) (l r s : List Bool) : Tally (Readout σ) :=
  let z := k.run a l r s
  let u := z.result
  ⟨u.value,u.gates,u.traffic+z.moves,u.control⟩

theorem drive_eq (k : Sink d σ) (a : σ) (l r s : List Bool) :
    drive k a l r s = replace (k.send a) (Marks.Head.drive d l r s) := by
  simp only [drive,Sink.agrees,update,replace,Marks.Head.drive]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.drive_eq
