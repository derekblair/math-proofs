import URMRawLookup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m j : ℕ}

def skipWord (u b base edges : List Bool) : Selection :=
  let z := selectWord base (applySkip base) edges u b
  { z with bits := invert z.bits }

theorem skipWord_eq (b : List Bool) (x : PinWord n m j) :
    skipWord (marks (2+(n+1))) b (record (cellLayout n m) x.base) (List.ofFn x.edges) =
      let z := bypassScan b x
      Selection.mk (record (cellLayout n m) z.out.value) b (marks (2+(n+1))) z.reads := by
  have h := select_eq (socket_lossless n) (fun v => ⟨v.required,x.base.data⟩)
    x.base (applySkip (record (cellLayout n m) x.base)) (skip_eq x.base) m x.edges b
  simp only [skipWord,h,invert_eq,bypassScan]

def mixWords (a : Bool) (xs ys : List Bool) :=
  let z := HeadTape.mix a xs ys [] 0 0
  (HeadTape.restore z.bits [] z.extra).1

theorem mixWords_eq (a : Bool) (x y : Cell n m) :
    mixWords a (record (cellLayout n m) x) (record (cellLayout n m) y) =
      record (cellLayout n m) (blend a x y).value := by
  simp only [mixWords,HeadTape.mix_cell,HeadTape.restore_eq,List.reverse_reverse,List.append_nil]

/-- Operate directly on the two raw operand strings. The third
copy of the socket timer remains available for the bypass pass. -/
def combine (u : List Bool) (a : Bool) (xs ys : List Bool) : List Bool × List Bool :=
  let l := duplicate u
  let r := duplicate l.kept
  let z := operate (parts l.made xs) (parts r.made ys)
  (mixWords a (pack z.best) (pack z.prod),r.kept)

theorem combine_eq (a : Bool) (x y : Cell n m) :
    combine (marks (2+(n+1))) a (record (cellLayout n m) x) (record (cellLayout n m) y) =
      (record (cellLayout n m) (blend a (compete x y).value (product x y).value).value,
        marks (2+(n+1))) := by
  simp only [combine,duplicate_eq,parts_eq,operate_eq,pack_eq,mixWords_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.skipWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.mixWords_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.combine_eq
