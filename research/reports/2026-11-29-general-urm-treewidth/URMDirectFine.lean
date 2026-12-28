import URMDirectControlled

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
/-- The tag destination distinguishes the two edge tags from
the single slot of an add or a drop. -/
inductive Field where
  | single (drop : Bool)
  | first
  | second

/-- Pending segment. The names are a separate plain tape while
the slot pair is read. -/
inductive Need where
  | single (drop : Bool)
  | names
  | slots (words : List Bool)

inductive State (α : Type) where
  | down (xs s c : List Bool) (z : α)
  | up (xs s c : List Bool) (z : α)
  | scan (field : Field) (xs s c : List Bool) (z : α)
  | word (again : Bool) (xs s c d : List Bool) (z : α)
  | pop (what : Need) (xs s c dst : List Bool) (z : α)
  | done (xs s c : List Bool) (z : α)
  | invalid

variable {α : Type} (f : Ports α)

def nextTag (xs s c : List Bool) (z : α) : Field → ℕ × State α
  | .single d => (15,.down xs (true::true::true::d::true::false::s) c (f.enterOne z))
  | .first => (7,.scan .second xs (true::false::s) c z)
  | .second => (9,.word true xs (false::true::false::s) c [] z)

def issue (xs s c dst : List Bool) (z : α) : Need → State α
  | .single d => .up xs s c (f.one d dst z)
  | .names => .pop (.slots dst) xs s c [] z
  | .slots w => .up xs s c (f.edge dst w z)

/-- Each transition has bounded local traffic. A callback is
still a separate client operation. The two unary clock sides
exchange roles at the end of the first endpoint. -/
def move : State α → ℕ × State α
  | .down (false::false::xs) s c z => (6,.up xs s c (f.leaf z))
  | .down (false::true::xs) s c z => (10,.down xs (false::true::s) c (f.enterTwo z))
  | .down (true::false::d::xs) s c z => (11,.scan (.single d) xs (false::s) c z)
  | .down (true::true::xs) s c z => (8,.scan .first xs (false::s) c z)
  | .scan h (true::xs) s c z => (7,.scan h xs (true::true::s) c z)
  | .scan h (false::xs) s c z => nextTag f xs s c z h
  | .word true xs s [] d z => (1,.word false xs s d [] z)
  | .word false xs s [] d z => (7,.down xs (true::true::false::s) d (f.enterOne z))
  | .word a (x::xs) s (_::c) d z => (12,.word a xs (true::x::s) c (true::d) z)
  | .up xs (false::false::s) c z => (6,.done xs s c z)
  | .up xs (false::true::s) c z => (10,.down xs (true::false::s) c (f.left z))
  | .up xs (true::false::s) c z => (6,.up xs s c (f.right z))
  | .up xs (true::true::false::s) c z => (9,.pop .names xs s c [] z)
  | .up xs (true::true::true::d::s) c z => (12,.pop (.single d) xs s c [] z)
  | .pop h xs (true::x::s) c d z => (7,.pop h xs s c (x::d) z)
  | .pop h xs (false::s) c d z => (3,issue f xs s c d z h)
  | .done xs s c z => (0,.done xs s c z)
  | _ => (1,.invalid)

inductive Path (ports : Ports α) : State α → ℕ → State α → Prop where
  | refl (s) : Path ports s 0 s
  | cons {s u v : State α} {p q : ℕ} (go : move ports s = (p,u)) (tail : Path ports u q v) :
      Path ports s (p+q) v

theorem single (s : State α) : Path f s (move f s).1 (move f s).2 := by
  have h : Path f s ((move f s).1+0) (move f s).2 :=
    Path.cons (p := (move f s).1) (u := (move f s).2) (q := 0) rfl (.refl _)
  simpa only [add_zero] using h

theorem append {s u v : State α} {p q : ℕ} (h : Path f s p u) (g : Path f u q v) :
    Path f s (p+q) v := by
  induction h with
  | refl => rw [zero_add]; exact g
  | cons go _ ih => rw [add_assoc]; exact .cons go (ih g)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.append
