import URMSpoolScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open KeyBits KeyBits.Canon Linker.Template
variable {b : ℕ} {α : Type}

/-- One global stack for the entire description. Append by pushing
the next bits, so a child never copies an ancestor's prefix. -/
structure Archive where
  bits : List Bool
  cost : ℕ

def Adds (a : Archive) (xs : List Bool) (d : Archive) :=
  d.bits = cells xs.reverse a.bits ∧ d.cost ≤ a.cost + 33*xs.length

theorem join_adds {a d e : Archive} {xs ys : List Bool}
    (h : Adds a xs d) (k : Adds d ys e) : Adds a (xs ++ ys) e := by
  refine ⟨by rw [k.1,h.1,List.reverse_append,cells_append],?_⟩
  rw [List.length_append]
  have i := h.2
  have j := k.2
  omega

def arity (x y : Bool) (a : Archive) : Archive :=
  ⟨true::y::true::x::a.bits,a.cost+8⟩

theorem arity_adds (x y : Bool) (a : Archive) : Adds a [x,y] (arity x y a) := by
  refine ⟨rfl,?_⟩
  simp only [arity,List.length_cons,List.length_nil]
  omega

/-- Both headers go on their own body before either body moves.
The reversed pile goes to a plain tape for the raw word reader. -/
def settle (a : Archive) (z : Bank) (tail : List Bool) : List Bool × Archive :=
  let k := sealMarks z.rows z.keys z.cost
  let u := sealMarks z.items z.acts k.cost
  let r := turn true k.out a.bits u.cost
  let s := turn true u.out r.out r.cost
  let t := turn false z.pile (false::tail) (s.cost+2)
  (t.out,⟨s.out,a.cost+t.cost⟩)

def rawFrame (xs : List (State b)) := tag xs.length (bodies xs)

theorem rawFrame_eq (xs : List (State b)) :
    rawFrame xs = (series (payloadField b)).write (xs.map payload) := by
  have eq : (xs.map payload).flatMap (payloadField b).write = bodies xs := by
    induction xs with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons,List.flatMap_cons,ih]
      rfl
  simp only [rawFrame,series,List.length_map,eq]

theorem seal_body (i : ℕ) (xs s t : List Bool) (n : ℕ) :
    sealMarks (tag i s) (cells xs t) n = ⟨cells (tag i xs) t,s,n+7*i+7⟩ := by
  rw [seal_eq,← cells_append,tag_tail]

theorem settle_spec (p : Codec α) (xs : List (State b)) (ys : List α)
    (a : Archive) (tail : List Bool) (c : ℕ) (le : c ≤ budget p xs ys) :
    let z := settle a (painted p xs ys fresh c) tail
    z.1 = (TableTape.pile xs (false::tail)).1 ∧
      Adds a (rawFrame xs ++ (series p).write ys) z.2 := by
  simp only [settle,painted,fresh,ones_stop,seal_body,turn_marked,turn_plain,
    flipped_spec,Adds,rawFrame,series,List.reverse_append,cells_append]
  have len := flipped_length xs
  simp only [tag_length,List.length_append,budget] at le ⊢
  exact ⟨rfl,rfl,by omega⟩

/-- Includes the initial stop of each private stack, all temporary
field transfers, the output stop on the pile and both list seals. -/
theorem finish_spec {p : Codec α} {xs : List (State b)} {ys : List α}
    {f : Bank → Bank} (h : Acts p xs ys f) (a : Archive) (tail : List Bool) :
    let z := settle a (f fresh) tail
    z.1 = (TableTape.pile xs (false::tail)).1 ∧
      Adds a ((series (payloadField b)).write (xs.map payload) ++ (series p).write ys) z.2 := by
  obtain ⟨c,hc,le⟩ := h fresh
  rw [hc,← rawFrame_eq]
  exact settle_spec p xs ys a tail c le

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.join_adds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.arity_adds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.rawFrame_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.seal_body
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.settle_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.finish_spec
