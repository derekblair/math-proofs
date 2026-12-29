import URMHeaderPeak
import URMHeaderCost
import URMDirectFront

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open KeyBits (tag)
open Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open CodeGen.Roster

/-- The live part has two unary fields before the named bits. The
indices certify their shape. Conversion itself takes only heads. -/
abbrev Tape (t q : ℕ) := {x : Head // ∃ xs, x.live = tag q (tag t xs)}

def pack (t q : ℕ) (xs f : List Bool) : Tape t q :=
  ⟨⟨tag q (tag t xs),f⟩,xs,rfl⟩

def start {t q : ℕ} (x : Tape t q) (h u : List Bool) : InputTape t × Head × ℕ :=
  let z := convert x.val h u
  (⟨z.input,by
    dsimp only [z]
    obtain ⟨⟨l,f⟩,xs,e⟩ := x
    change l = tag q (tag t xs) at e
    subst l
    exact ⟨xs,(convert_eq q (tag t xs) f h u).1⟩⟩,z.spare,z.paid)

def spent (t q : ℕ) (xs f h u : List Bool) :=
  (convert (pack t q xs f).val h u).input.free

theorem spent_length (t q : ℕ) (xs f h u : List Bool) :
    (spent t q xs f h u).length = q+1+f.length :=
  (convert_eq q (tag t xs) f h u).2.1

theorem start_eq (t q : ℕ) (xs f h u : List Bool) :
    let z := convert (pack t q xs f).val h u
    start (pack t q xs f) h u = (prefixed t xs (spent t q xs f h u),z.spare,fee q) := by
  obtain ⟨a,_,_,_,p,_⟩ := convert_eq q (tag t xs) f h u
  apply Prod.ext
  · apply Subtype.ext
    change (convert ⟨tag q (tag t xs),f⟩ h u).input =
      ⟨tag t xs,(convert ⟨tag q (tag t xs),f⟩ h u).input.free⟩
    exact (congrArg (fun l => Head.mk l (convert ⟨tag q (tag t xs),f⟩ h u).input.free) a)
  · exact Prod.ext rfl p

/-- Return the real source after both reads. The second tag
remains untouched until the slot splitter consumes it. -/
theorem split_eq (t q : ℕ) (xs f h u : List Bool) :
    let x := (start (pack t q xs f) h u).1
    let s := Slots.splitInput x.val
    let r := s.1.source
    r.live = xs ∧ r.free = (tag t []).reverse ++ spent t q xs f h u ∧
      r.free.length = t+1+(q+1+f.length) ∧ s.2.2 = 10*(t+1) := by
  simp only [start_eq,prefixed,Slots.split_eq,Slots.ready,List.length_append,
    List.length_reverse,KeyBits.tag_length,List.length_nil,add_zero,spent_length]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem scan_eq (t B N q m : ℕ) (x : InputTape t) (w : Head) (g : List Bool)
    (eq : w.live = (Setup.word q).live) :
    Front.scan t B N q m x w g = Front.scan t B N q m x (Setup.word q) g := by
  obtain ⟨_,a,b⟩ := CodeGen.Emit.Feed.clock_eq w
  obtain ⟨_,c,d⟩ := CodeGen.Emit.Feed.clock_eq (Setup.word q)
  simp only [Front.scan,Front.prepare,a,b,c,d,eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.spent_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.start_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.split_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.scan_eq
