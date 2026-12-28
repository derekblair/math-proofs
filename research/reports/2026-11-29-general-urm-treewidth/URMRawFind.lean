import URMRawScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open Forest.Stream.Returns (Head)

structure Capture where
  hit : Option (List Bool)
  data : Spindle.Pack
  output : Head

/-- A dedicated bit distinguishes a zero-width hit from no hit. -/
def capture (bs f : List Bool) (v : Spindle.Pack) : Capture :=
  let z := scanRows bs f ⟨v,false⟩
  let t := Spindle.settle z.2.data ⟨[],[]⟩
  ⟨if z.2.lock then some t.2.live else none,t.1,t.2⟩

theorem unstore (x : Option (List Bool)) :
    (if x.isSome then some (stash x).reverse else none) = x := by
  cases x <;> simp [stash]

theorem capture_spec (bs f : List Bool) {v : Spindle.Pack} {d : ℕ} {src : List Bool}
    (ok : Spindle.linked v d ⟨[],src⟩ []) :
    let z := capture bs f v
    let a := gather bs (marks d) ⟨[],src⟩ none 0
    z.hit = a.hit ∧ Spindle.linked z.data d ⟨[],home a.head⟩ [] ∧
      z.data.work ≤ v.work+bs.length*(32*d+9)+3 ∧
      Spindle.size z.data+Spindle.cells z.output ≤ Spindle.size v+7*(bs.length*d) := by
  have start : matchesHit ⟨v,false⟩ d ⟨[],src⟩ none := ⟨ok,rfl⟩
  obtain ⟨_,_,active,fee,cap⟩ := scanRows_spec bs f 0 start
  obtain ⟨ready,out,paid,bound⟩ := Spindle.settle_spec active.1 ⟨[],[]⟩
  have lock := active.2
  obtain ⟨a,b⟩ := gather_extent bs d ⟨[],src⟩ none 0
  simp only [List.length_nil,stash,zero_add] at a b
  simp only [List.append_nil] at out
  refine ⟨?_,ready,?_,?_⟩
  · simp only [capture,lock,out,unstore]
  · simp only [capture,paid]
    rw [show bs.length*(32*d+9) = bs.length*(22*d+9)+10*(bs.length*d) by ring]
    omega
  · simp only [capture]
    rw [show bs.length*(5*d) = 5*(bs.length*d) by ring] at cap
    have zero : Spindle.cells ⟨[],[]⟩ = 0 := rfl
    omega

def loadPick (bs u xs : List Bool) :=
  capture bs [] (Spindle.load ⟨u,[]⟩ ⟨xs,[]⟩ [] [] [] [] [])

theorem loadPick_spec (k d : ℕ) (a : Bus k) (xs : List Bool) :
    let z := loadPick (List.ofFn a) (marks d) xs
    let h := gather (List.ofFn a) (marks d) ⟨[],xs⟩ none 0
    z.hit = h.hit ∧ z.data.field.source.live = xs ∧
      z.data.field.timer.live = marks d ∧ z.data.work ≤ k*(32*d+9)+3 := by
  have ok := Spindle.load_linked ⟨marks d,[]⟩ ⟨xs,[]⟩ [] [] [] [] [] (d := d) rfl
  obtain ⟨hit,ready,fee,_⟩ := capture_spec (List.ofFn a) [] ok
  have back := congrArg Cursor.src ready.2.2.1
  have orig := (gather_spec k d a ⟨[],xs⟩ none 0).1
  rw [orig] at back
  refine ⟨hit,back,ready.2.1,?_⟩
  rw [List.length_ofFn] at fee
  simpa only [loadPick,Spindle.load,zero_add] using fee

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.unstore
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.capture_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.loadPick_spec
