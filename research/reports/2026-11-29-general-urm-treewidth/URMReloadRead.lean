import URMReloadPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Stream.Returns (Head)
open KeyBits (fieldWidth)
variable {h k : Head}

/-- Copy from the delivered head and return the restored source
and scratch tapes alongside the mask, count and work. -/
def sample (b w : ℕ) (s : Source h) : Source h × Align.Measured :=
  let c := refresh s
  let a := Align.activity b c.2.made [] 0
  let u := Align.skipBits (b*(1+w)) a.2.1 0
  let t := Align.strides (3*w) u.1 (3*w)
  (c.1,⟨c.2.kept,a.1,t.1,c.2.extra+a.2.2+u.2+t.2.2⟩)

theorem sample_eq (b w : ℕ) (s : Source h) :
    (sample b w s).2 = Align.measure b w h.live := by
  simp only [sample,refresh_eq,Align.measure]

def distribute (b m w q j : ℕ) (s : Source h) : Source h × Align.Child :=
  let c := refresh s
  let f := Offer.fan b c.2.made [] [] [] 0
  let t := Align.skipBits (Align.span b m w) f.rest 0
  let r := Align.readRanks (b+m) w t.1
  let a := Align.enable q f.main
  let u := Align.enable m f.first
  let v := Align.enable j f.second
  (c.1,⟨c.2.kept,a.1,u.1,v.1,r.all,r.rest,c.2.extra+f.work+t.2+r.work+a.2+u.2+v.2⟩)

theorem distribute_eq (b m w q j : ℕ) (s : Source h) :
    (distribute b m w q j s).2 = Align.child b m w q j h.live := by
  simp only [distribute,refresh_eq,Align.child]

def unary (b m : ℕ) (s : Source h) (bits : List Bool) : Source h × Output Bool :=
  let x := distribute b m (fieldWidth b 0 m) (m+1) 0 s
  let z := Offer.route b 1 m 0 (slotDepth b b (m+1)) bits
  let r := Align.probes x.2.density z.all
  let l := Align.leftSlots x.2.own x.2.ranks z.left
  let a := dense r.1
  let c := side l.1
  (x.1,bill (insertPrice b 0 m) (a.1 && c.1,a.2+c.2+1+(x.2.work+z.work+r.2+l.2)))

def binary (b m j : ℕ) (cached : Bool) (s : Source h × Source k) (bits : List Bool) :
    (Source h × Source k) × Output Bool :=
  let x := distribute b m (fieldWidth b 0 m) (m+j) j s.1
  let y := distribute b j (fieldWidth b 0 j) 0 0 s.2
  let z := Offer.route b 0 m j (slotDepth b b (m+j)) bits
  let r := Align.probes x.2.density z.all
  let l := Align.leftSlots x.2.own x.2.ranks z.left
  let t := Align.slots x.2.other y.2.own y.2.ranks z.right
  let a := dense r.1
  let c := side l.1
  let e := side t.1
  let ok := deliver cached
  ((x.1,y.1),bill (CodeGen.joinPrice b 0 0 m j)
    (ok.1 && (a.1 && (c.1 && e.1)),ok.2+a.2+c.2+e.2+3+
      (x.2.work+y.2.work+z.work+r.2+l.2+t.2)))

theorem unary_eq (b m : ℕ) (s : Source h) (bits : List Bool) :
    (unary b m s bits).2 = bill (insertPrice b 0 m) (Align.one b 0 m h.live bits) := by
  simp only [unary,distribute_eq,Align.one]

theorem binary_eq (b m j : ℕ) (cached : Bool) (s : Source h × Source k) (bits : List Bool) :
    (binary b m j cached s bits).2 =
      bill (CodeGen.joinPrice b 0 0 m j) (Align.two b 0 0 m j cached h.live k.live bits) := by
  simp only [binary,distribute_eq,Align.two]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.sample_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.distribute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.unary_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.binary_eq
