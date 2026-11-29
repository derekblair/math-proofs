import LiteralFour
namespace LiteralFour

abbrev E := Fin 21
abbrev V := Fin 14

def graphEdges : Array (V × V) := #[(0, 7),(0, 8),(0, 13),(1, 6),(1, 9),(1, 12),(2, 10),(2, 12),(2, 13),(3, 4),(3, 7),(3, 9),(4, 5),(4, 10),(5, 6),(5, 8),(6, 7),(8, 9),(10, 11),(11, 12),(11, 13)]
def stars : Array (E × E × E) := #[(0, 1, 2),(3, 4, 5),(7, 8, 6),(10, 11, 9),(13, 12, 9),(12, 14, 15),(14, 16, 3),(16, 0, 10),(15, 17, 1),(17, 4, 11),(13, 18, 6),(18, 19, 20),(19, 5, 7),(20, 2, 8)]

def proper (f : E → Color) : Prop := ∀ i : V,
  let (p,a,b) := stars[i.val]!
  f a ≠ f p ∧ f b ≠ f p ∧ f a ≠ f b

theorem port_three : ∀ (m : Fin 4) (p a b : Color),
    a ≠ p → b ≠ p → a ≠ b → (port m p ^^^ port m a ^^^ port m b) = 0 := by decide +kernel

theorem literal_graph_uncolorable : ¬ ∃ f : E → Color, proper f := by
  rintro ⟨f,h⟩
  let x := (((((port 0 (f 0)) ^^^ (port 3 (f 10))) ^^^ (port 1 (f 3))) ^^^ (((port 1 (f 4)) ^^^ (port 3 (f 11))) ^^^ (port 0 (f 1)))) ^^^ (port 3 (f 9)))
  let y := ((((port 1 (f 5)) ^^^ (port 2 (f 7))) ^^^ ((port 0 (f 2)) ^^^ (port 2 (f 8)))) ^^^ (port 2 (f 6)))
  have ha : Flows a (f 13) x := (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 0 (f 0)) (Flows.leaf 3 (f 10)) (h 7).1 (h 7).2.1 (h 7).2.2) (Flows.leaf 1 (f 3)) (h 6).1 (h 6).2.1 (h 6).2.2) (Flows.fork (Flows.fork (Flows.leaf 1 (f 4)) (Flows.leaf 3 (f 11)) (h 9).1 (h 9).2.1 (h 9).2.2) (Flows.leaf 0 (f 1)) (h 8).1 (h 8).2.1 (h 8).2.2) (h 5).1 (h 5).2.1 (h 5).2.2) (Flows.leaf 3 (f 9)) (h 4).1 (h 4).2.1 (h 4).2.2)
  have hb : Flows b (f 13) y := (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 1 (f 5)) (Flows.leaf 2 (f 7)) (h 12).1 (h 12).2.1 (h 12).2.2) (Flows.fork (Flows.leaf 0 (f 2)) (Flows.leaf 2 (f 8)) (h 13).1 (h 13).2.1 (h 13).2.2) (h 11).1 (h 11).2.1 (h 11).2.2) (Flows.leaf 2 (f 6)) (h 10).1 (h 10).2.1 (h 10).2.2)

  have z0 := port_three 0 (f 0) (f 1) (f 2) (h 0).1 (h 0).2.1 (h 0).2.2
  have z1 := port_three 1 (f 3) (f 4) (f 5) (h 1).1 (h 1).2.1 (h 1).2.2
  have z2 := port_three 2 (f 7) (f 8) (f 6) (h 2).1 (h 2).2.1 (h 2).2.2
  have z3 := port_three 3 (f 10) (f 11) (f 9) (h 3).1 (h 3).2.1 (h 3).2.2
  have eq : x ^^^ y = 0 := calc
    _ = (port 0 (f 0) ^^^ port 0 (f 1) ^^^ port 0 (f 2)) ^^^ (port 1 (f 3) ^^^ port 1 (f 4) ^^^ port 1 (f 5)) ^^^ (port 2 (f 7) ^^^ port 2 (f 8) ^^^ port 2 (f 6)) ^^^ (port 3 (f 10) ^^^ port 3 (f 11) ^^^ port 3 (f 9)) := by dsimp [x,y]; ac_rfl
    _ = 0 := by rw [z0,z1,z2,z3]; decide
  exact literal_no_flow ⟨f 13,x,ha,((BitVec.xor_eq_zero_iff.mp eq).symm ▸ hb)⟩
#print axioms literal_graph_uncolorable
end LiteralFour
