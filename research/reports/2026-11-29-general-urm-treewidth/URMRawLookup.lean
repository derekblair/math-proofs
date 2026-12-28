import URMRawParts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m j : ℕ}

structure Wire where
  base : List Bool
  edges : List Bool
  regs : List Bool

def wire (x : PinWord n m j) : Wire :=
  ⟨record (cellLayout n m) x.base,List.ofFn x.edges,List.ofFn x.regs⟩

def sockets (u b : List Bool) (x : Wire) :=
  let c := duplicate u
  selectWord x.base (applyEdge c.made x.base) x.edges c.kept b

theorem sockets_eq (b : List Bool) (x : PinWord n m j) :
    sockets (marks (2+(n+1))) b (wire x) =
      let z := sweep (socketLayout n)
        (fun v => ⟨v.allowed,⟨v.weight,x.base.data.residue⟩⟩) x.base m x.edges b
      Selection.mk (record (cellLayout n m) z.out.value) b (marks (2+(n+1))) z.reads := by
  rw [sockets,duplicate_eq]
  exact select_eq (socket_lossless n)
    (fun v => ⟨v.allowed,⟨v.weight,x.base.data.residue⟩⟩) x.base
    (applyEdge (marks (2+(n+1))) (record (cellLayout n m) x.base)) (edge_eq x.base) m x.edges b

theorem registers_eq (s : List Bool) (x : Cell n m) (a : Bus j) :
    selectWord (record (cellLayout n m) x) id (List.ofFn a) (marks (cellBits n m)) s =
      let z := sweep (cellLayout n m) id x j a s
      Selection.mk (record (cellLayout n m) z.out.value) s (marks (cellBits n m)) z.reads :=
  select_eq (cell_lossless n m) id x id (fun _ => rfl) j a s

structure Access where
  bits : List Bool
  bank : List Bool
  stack : List Bool
  clocks : Widths
  reads : ℕ

def lookupWire (u : Widths) (b s : List Bool) (x : Wire) : Access :=
  let e := sockets u.socket b x
  let r := selectWord e.bits id x.regs u.cell s
  ⟨r.bits,e.file,r.file,⟨e.timer,r.timer⟩,e.reads+r.reads⟩

theorem lookupWire_eq (b s : List Bool) (x : PinWord n m j) :
    lookupWire (widths n m) b s (wire x) =
      let z := plug b s x
      Access.mk (record (cellLayout n m) z.out.value) b s (widths n m) z.reads := by
  simp only [lookupWire,widths,sockets_eq]
  simp only [wire,registers_eq,plug]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.sockets_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.registers_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.lookupWire_eq
