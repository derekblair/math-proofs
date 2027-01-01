import URMDirectClose
import URMSpoolExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits Linker Linker.Template Linker.Producer
variable {b : ℕ}

/-- Count the incoming archive and all five bank tapes. Also keep
both sealed bodies, both archive outputs and the plain pile, even
though a consumer can release each of these after its last use. -/
def settleCells (a : Archive) (z : Bank) :=
  let k := sealMarks z.rows z.keys z.cost
  let u := sealMarks z.items z.acts k.cost
  let r := turn true k.out a.bits u.cost
  let s := turn true u.out r.out r.cost
  let t := turn false z.pile [false] (s.cost+2)
  a.bits.length + z.pile.length + z.rows.length + z.keys.length +
    z.items.length + z.acts.length + k.out.length + u.out.length +
    r.out.length + s.out.length + t.out.length

/-- Two units per archive cell pay for its construction. Carry a
maximum of settlement observations, in doubled units to avoid
rounding when charging the last release. -/
def Settled (a : Archive) (high : ℕ) :=
  2*a.bits.length ≤ a.cost ∧ 2*high ≤ 11*a.bits.length

theorem settled_arity (x y : Bool) (a : Archive) (high : ℕ) (h : Settled a high) :
    Settled (arity x y a) high := by
  simp only [Settled,arity,List.length_cons] at h ⊢
  omega

theorem settled_bank {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) (high : ℕ)
    (h : Settled a high) :
    Settled (settle a (step fresh) []).2 (max high (settleCells a (step fresh))) := by
  obtain ⟨c,eq,_⟩ := fits fresh
  rw [eq]
  simp only [Settled,settleCells,settle,painted,fresh,ones_stop,seal_body,turn_marked,
    turn_plain,cells_length,flipped_length,List.length_reverse,List.length_append,
    tag_length,List.length_cons,List.length_nil] at h ⊢
  omega

/-- Use the layer's returned bank, including the nested join groups.
The old step is used only for its specification. -/
theorem settled_close {α : Type} {p : Codec α} {ys : List α} {start d : Archive}
    {prior data stack : List Bool} (a : Param b) (m : ℕ) (t : Tree b)
    (past : Adds start prior d) (prev : ℕ) (f : Bank → Layer b) (step : Bank → Bank)
    (same : ∀ z, (f z).1 = (step z,price a m t))
    (fits : Handles p (layer m t ys) step)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data)
    (bill : prev + nodeFee a m t = total (nodeFee a m) t)
    (trail : Trail b stack (delay m t) (rightDepth t))
    (high : ℕ) (h : Settled d high) :
    Settled (close a m t past prev f step same fits order bill trail).archive
      (max high (settleCells d (f fresh).1.1)) := by
  change Settled (settle d (f fresh).1.1 []).2 _
  rw [same fresh]
  exact settled_bank (p := p) (xs := rawStates m t) (ys := ys) (step := step) fits d high h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settled_arity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settled_bank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settled_close
