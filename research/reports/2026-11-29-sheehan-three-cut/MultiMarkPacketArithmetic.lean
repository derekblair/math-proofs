import Std.Tactic

namespace MultiMarkParity

abbrev MarkPair := Bool × Bool
def hit (b : Bool) : Nat := if b then 1 else 0
def avoid : List MarkPair → Nat
  | [] => 0
  | (a,b)::ps => hit (!a && !b) + avoid ps
def inside : List MarkPair → Nat
  | [] => 0
  | (a,b)::ps => hit (a && b) + inside ps
def inc : List MarkPair → Nat
  | [] => 0
  | (a,b)::ps => hit a + hit b + inc ps

theorem pair_law (a b : Bool) :
    hit (!a && !b) + hit a + hit b = 1 + hit (a && b) := by
  cases a <;> cases b <;> decide

theorem packet_law (ps : List MarkPair) :
    avoid ps + inc ps = ps.length + inside ps := by
  induction ps with
  | nil => rfl
  | cons h ps ih =>
    rcases h with ⟨a,b⟩
    simp only [avoid, inc, inside, List.length_cons]
    have hh := pair_law a b
    omega

theorem even_packet (ps : List MarkPair)
    (h₁ : ps.length % 2 = 0) (h₂ : inc ps % 2 = 0) :
    avoid ps % 2 = inside ps % 2 := by
  have h := packet_law ps
  omega

def square (a b c d : Bool) : List MarkPair :=
  [(a,c),(a,d),(b,c),(b,d)]
def sixCycle (a b c x y z : Bool) : List MarkPair :=
  [(a,y),(a,z),(b,x),(b,z),(c,x),(c,y)]
def twoTriangles (p a b c d : Bool) : List MarkPair :=
  [(p,a),(p,b),(p,c),(p,d),(a,d),(b,c)]

theorem square_even (a b c d : Bool) :
    avoid (square a b c d) % 2 = inside (square a b c d) % 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem six_even (a b c x y z : Bool) :
    avoid (sixCycle a b c x y z) % 2 = inside (sixCycle a b c x y z) % 2 := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide
theorem two_triangles_even (p a b c d : Bool) :
    avoid (twoTriangles p a b c d) % 2 = inside (twoTriangles p a b c d) % 2 := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closing_marks (n m : Nat) (hm : m≤n) :
    (n-m)%2=(n+m)%2 := by omega

#print axioms pair_law
#print axioms packet_law
#print axioms even_packet
#print axioms square_even
#print axioms six_even
#print axioms two_triangles_even
#print axioms closing_marks
end MultiMarkParity
