import URMForwardRank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
open Routing
variable {m : ℕ}

/-- The current masks and remaining index are the only data carried
to the next decision. Even the cost counters update on the way in. -/
def follow (p : Test m) :
    List (Fin m) → Bus m → Bus m → Bus (m+1) → ℕ → ℕ → ℕ → Measured (Bus m)
  | [], q, _, _, g, r, w => ⟨⟨q,g⟩,r,w⟩
  | i::es, q, d, x, g, r, w =>
    let a := p q (patchBit i false d)
    let b := balance x a.out.value
    let s := turn i b.value.2 q d
    follow p es s.value.1 s.value.2 b.value.1
      (g+a.out.gates+b.gates+s.gates) (r+a.reads) (w+a.writes)

theorem follow_eq (p : Test m) (es : List (Fin m)) (q d : Bus m)
    (x : Bus (m+1)) (g r w : ℕ) :
    let z := down p es q d x
    follow p es q d x g r w =
      ⟨⟨z.out.value,g+z.out.gates⟩,r+z.reads,w+z.writes⟩ := by
  induction es generalizing q d x g r w with
  | nil => rfl
  | cons i es ih =>
    simp only [follow,ih,down,add_assoc]

def unrank (p : Test m) (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :=
  follow p es q d x 0 0 0

theorem unrank_eq (p : Test m) (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    unrank p es q d x = down p es q d x := by
  simp only [unrank,follow_eq,zero_add] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.follow_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.unrank_eq
