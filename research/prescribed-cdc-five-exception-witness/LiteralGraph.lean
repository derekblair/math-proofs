import LiteralFive
namespace LiteralFive

abbrev E := Fin 27
abbrev V := Fin 18

def graphEdges : Array (V × V) := #[(0, 9),(0, 10),(0, 17),(1, 8),(1, 11),(1, 16),(2, 14),(2, 16),(2, 17),(3, 9),(3, 11),(3, 12),(4, 6),(4, 12),(4, 13),(5, 6),(5, 12),(5, 13),(6, 7),(7, 8),(7, 10),(8, 9),(10, 11),(13, 14),(14, 15),(15, 16),(15, 17)]
def stars : Array (E × E × E) := #[(0, 1, 2),(3, 4, 5),(7, 8, 6),(9, 10, 11),(12, 13, 14),(17, 15, 16),(15, 18, 12),(18, 19, 20),(19, 21, 3),(21, 0, 9),(20, 22, 1),(22, 4, 10),(16, 11, 13),(17, 23, 14),(23, 24, 6),(24, 25, 26),(25, 5, 7),(26, 2, 8)]

def proper (f : E → Color) : Prop := ∀ i : V,
  let (p,a,b) := stars[i.val]!
  f a ≠ f p ∧ f b ≠ f p ∧ f a ≠ f b

theorem port_three : ∀ (m : Fin 5) (p a b : Color),
    a ≠ p → b ≠ p → a ≠ b → (port m p ^^^ port m a ^^^ port m b) = 0 := by decide +kernel

theorem literal_graph_uncolorable : ¬ ∃ f : E → Color, proper f := by
  rintro ⟨f,h⟩
  let x := ((((((port 0 (f 0)) ^^^ (port 3 (f 9))) ^^^ (port 1 (f 3))) ^^^ (((port 1 (f 4)) ^^^ (port 3 (f 10))) ^^^ (port 0 (f 1)))) ^^^ (port 4 (f 12))) ^^^ ((port 3 (f 11)) ^^^ (port 4 (f 13))))
  let y := (((((port 1 (f 5)) ^^^ (port 2 (f 7))) ^^^ ((port 0 (f 2)) ^^^ (port 2 (f 8)))) ^^^ (port 2 (f 6))) ^^^ (port 4 (f 14)))
  have ha : Flows a (f 17) x := (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 0 (f 0)) (Flows.leaf 3 (f 9)) (h 9).1 (h 9).2.1 (h 9).2.2) (Flows.leaf 1 (f 3)) (h 8).1 (h 8).2.1 (h 8).2.2) (Flows.fork (Flows.fork (Flows.leaf 1 (f 4)) (Flows.leaf 3 (f 10)) (h 11).1 (h 11).2.1 (h 11).2.2) (Flows.leaf 0 (f 1)) (h 10).1 (h 10).2.1 (h 10).2.2) (h 7).1 (h 7).2.1 (h 7).2.2) (Flows.leaf 4 (f 12)) (h 6).1 (h 6).2.1 (h 6).2.2) (Flows.fork (Flows.leaf 3 (f 11)) (Flows.leaf 4 (f 13)) (h 12).1 (h 12).2.1 (h 12).2.2) (h 5).1 (h 5).2.1 (h 5).2.2)
  have hb : Flows b (f 17) y := (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 1 (f 5)) (Flows.leaf 2 (f 7)) (h 16).1 (h 16).2.1 (h 16).2.2) (Flows.fork (Flows.leaf 0 (f 2)) (Flows.leaf 2 (f 8)) (h 17).1 (h 17).2.1 (h 17).2.2) (h 15).1 (h 15).2.1 (h 15).2.2) (Flows.leaf 2 (f 6)) (h 14).1 (h 14).2.1 (h 14).2.2) (Flows.leaf 4 (f 14)) (h 13).1 (h 13).2.1 (h 13).2.2)

  have z0 := port_three 0 (f 0) (f 1) (f 2) (h 0).1 (h 0).2.1 (h 0).2.2
  have z1 := port_three 1 (f 3) (f 4) (f 5) (h 1).1 (h 1).2.1 (h 1).2.2
  have z2 := port_three 2 (f 7) (f 8) (f 6) (h 2).1 (h 2).2.1 (h 2).2.2
  have z3 := port_three 3 (f 9) (f 10) (f 11) (h 3).1 (h 3).2.1 (h 3).2.2
  have z4 := port_three 4 (f 12) (f 13) (f 14) (h 4).1 (h 4).2.1 (h 4).2.2
  have eq : x ^^^ y = 0 := calc
    _ = (port 0 (f 0) ^^^ port 0 (f 1) ^^^ port 0 (f 2)) ^^^ (port 1 (f 3) ^^^ port 1 (f 4) ^^^ port 1 (f 5)) ^^^ (port 2 (f 7) ^^^ port 2 (f 8) ^^^ port 2 (f 6)) ^^^ (port 3 (f 9) ^^^ port 3 (f 10) ^^^ port 3 (f 11)) ^^^ (port 4 (f 12) ^^^ port 4 (f 13) ^^^ port 4 (f 14)) := by dsimp [x,y]; ac_rfl
    _ = 0 := by rw [z0,z1,z2,z3,z4]; decide
  exact literal_no_flow ⟨f 17,x,ha,((BitVec.xor_eq_zero_iff.mp eq).symm ▸ hb)⟩
#print axioms literal_graph_uncolorable
end LiteralFive
