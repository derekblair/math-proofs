import URMDirectSettlementChain

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open KeyBits Linker.Template
open Returns (Head putBit putPair)
variable {b : ℕ}

/-- Replay a completed bank, consuming stale cells on each of the
five destinations. This interface does not simulate nested emission. -/
def loadBank (z : Bank) (f : FreeSides) : FreeSides :=
  ⟨f.archive,f.pile.drop z.pile.length,f.rows.drop z.rows.length,
    f.keys.drop z.keys.length,f.items.drop z.items.length,f.acts.drop z.acts.length,f.plain⟩

theorem load_le (z : Bank) (f : FreeSides) : (loadBank z f).size ≤ f.size := by
  simp only [loadBank,FreeSides.size,List.length_drop]
  omega

/-- F is the sum of *all* seven free lengths. The live archive
consumes two units per bit. The excess work pays for F beyond
the initial seed, without resetting any head between siblings. -/
def Funded (seed : ℕ) (a : Archive) (f : FreeSides) :=
  2*a.bits.length + f.size ≤ a.cost + seed

abbrev Route := FreeSides → FreeSides → ℕ → Prop

def followed (p q : Route) : Route := fun f g high =>
  ∃ u i j, p f u i ∧ q u g j ∧ high = max i j

def Paid (a d : Archive) (p : Route) :=
  a.cost+a.bits.length ≤ d.cost+d.bits.length ∧ ∀ seed f, Funded seed a f →
    ∃ g high, p f g high ∧ Funded seed d g ∧ high ≤ d.cost+d.bits.length+seed

theorem followed_paid {a d e : Archive} {p q : Route} (h : Paid a d p) (k : Paid d e q) :
    Paid a e (followed p q) := by
  refine ⟨h.1.trans k.1,?_⟩
  intro seed f ok
  obtain ⟨u,i,first,left,hi⟩ := h.2 seed f ok
  obtain ⟨g,j,last,right,hj⟩ := k.2 seed u left
  exact ⟨g,max i j,⟨u,i,j,first,last,rfl⟩,right,
    max_le (hi.trans (Nat.add_le_add_right k.1 _)) hj⟩

def header (x y : Bool) (a : Archive) : Route := fun f g high =>
  let h := putPair true y (putPair true x ⟨a.bits,f.archive⟩)
  g = {f with archive := h.free} ∧ high = h.live.length + g.size

theorem header_paid (x y : Bool) (a : Archive) : Paid a (arity x y a) (header x y a) := by
  refine ⟨by simp only [arity,List.length_cons]; omega,?_⟩
  intro seed f ok
  let g := {f with archive := f.archive.tail.tail.tail.tail}
  have size : g.size ≤ f.size := by
    simp only [g,FreeSides.size,List.length_tail]
    omega
  refine ⟨g,(arity x y a).bits.length+g.size,⟨rfl,rfl⟩,?_,?_⟩
  all_goals simp only [Funded,arity,List.length_cons] at ok ⊢ <;> omega

/-- Charge grouped loading against the pre-load free lengths. Use
the debited sides for the transfer witnesses and next callback. -/
def batch (a : Archive) (z : Bank) : Route := fun f g high =>
  legsTo a z (loadBank z f) g ∧ high = settleCells a z + f.size

theorem bank_budget {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) :
    let z := step fresh
    let d := (settle a z []).2
    a.cost+a.bits.length ≤ d.cost+d.bits.length ∧
      2*d.bits.length + discarded a z + z.cost + a.cost ≤ 2*a.bits.length + d.cost ∧
      settleCells a z + z.cost + a.cost ≤ 2*a.bits.length + d.cost + d.bits.length := by
  obtain ⟨c,eq,_⟩ := fits fresh
  simp only [eq,discarded,settleCells,settle,painted,fresh,ones_stop,seal_body,turn_marked,
    turn_plain,cells_length,flipped_length,List.length_reverse,List.length_append,
    tag_length,List.length_cons,List.length_nil]
  omega

theorem batch_paid {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) :
    Paid a (settle a (step fresh) []).2 (batch a (step fresh)) := by
  obtain ⟨mono,growth,space⟩ := bank_budget fits a
  refine ⟨mono,?_⟩
  intro seed f ok
  have debit := load_le (step fresh) f
  obtain ⟨g,legs,bound⟩ := carry_bank fits a (loadBank (step fresh) f)
  refine ⟨g,settleCells a (step fresh) + f.size,⟨legs,rfl⟩,?_,?_⟩
  all_goals simp only [Funded] at ok ⊢ <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.batch_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.load_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.followed_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.header_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.bank_budget
