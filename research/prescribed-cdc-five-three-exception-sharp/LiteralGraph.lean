import LiteralThree
namespace LiteralThree

abbrev E := Fin 33
abbrev V := Fin 21

def graphEdges : Array (V × V) := #[(0, 6),(0, 10),(0, 12),(0, 14),(1, 15),(1, 18),(1, 20),(2, 9),(2, 12),(2, 13),(2, 17),(2, 20),(3, 5),(3, 18),(3, 19),(4, 10),(4, 11),(4, 13),(5, 6),(5, 14),(6, 7),(7, 8),(7, 13),(8, 9),(8, 11),(9, 10),(11, 12),(14, 15),(15, 16),(16, 17),(16, 19),(17, 18),(19, 20)]
def stars : Array (List E) := #[[1,2,0,3],[5,6,4],[7,8,9,10,11],[12,13,14],[15,16,17],[19,18,12],[18,20,0],[20,21,22],[21,23,24],[23,25,7],[25,15,1],[24,26,16],[26,8,2],[22,17,9],[19,27,3],[27,28,4],[28,29,30],[29,31,10],[31,13,5],[30,32,14],[32,11,6]]

def encode (c : Color) : BitVec 2 := BitVec.ofNat 2 (c.val+1)

def scalar : List Color → BitVec 2
  | [] => 0
  | c::cs => encode c ^^^ scalar cs

def liftPort (m : Fin 5) (x : BitVec 2) : BitVec 10 :=
  x.setWidth 10 <<< (2*m.val)

def packed (m : Fin 5) : List Color → BitVec 10
  | [] => 0
  | c::cs => port m c ^^^ packed m cs

theorem port_eq_lift : ∀ (m : Fin 5) (c : Color), port m c = liftPort m (encode c) := by decide +kernel

theorem packed_eq (m : Fin 5) (cs : List Color) : packed m cs = liftPort m (scalar cs) := by
  induction cs with
  | nil => simp [packed, scalar, liftPort]
  | cons c cs ih =>
    rw [packed, port_eq_lift, ih, scalar]
    simp [liftPort, BitVec.shiftLeft_xor_distrib]

theorem packed_zero (m : Fin 5) {cs : List Color} (h : scalar cs = 0) : packed m cs = 0 := by
  simp [packed_eq,h,liftPort]

def balanced (f : E → Color) : Prop := ∀ i : V, scalar ((stars[i.val]!).map f) = 0

theorem three_distinct : ∀ (p a b : Color), scalar [p,a,b] = 0 → a ≠ p ∧ b ≠ p ∧ a ≠ b := by
  decide +kernel

theorem literal_graph_noflow : ¬ ∃ f : E → Color, balanced f := by
  rintro ⟨f,hf⟩

  have h5 := three_distinct (f 19) (f 18) (f 12) (hf 5)
  have h6 := three_distinct (f 18) (f 20) (f 0) (hf 6)
  have h7 := three_distinct (f 20) (f 21) (f 22) (hf 7)
  have h8 := three_distinct (f 21) (f 23) (f 24) (hf 8)
  have h9 := three_distinct (f 23) (f 25) (f 7) (hf 9)
  have h10 := three_distinct (f 25) (f 15) (f 1) (hf 10)
  have h11 := three_distinct (f 24) (f 26) (f 16) (hf 11)
  have h12 := three_distinct (f 26) (f 8) (f 2) (hf 12)
  have h13 := three_distinct (f 22) (f 17) (f 9) (hf 13)
  have h14 := three_distinct (f 19) (f 27) (f 3) (hf 14)
  have h15 := three_distinct (f 27) (f 28) (f 4) (hf 15)
  have h16 := three_distinct (f 28) (f 29) (f 30) (hf 16)
  have h17 := three_distinct (f 29) (f 31) (f 10) (hf 17)
  have h18 := three_distinct (f 31) (f 13) (f 5) (hf 18)
  have h19 := three_distinct (f 30) (f 32) (f 14) (hf 19)
  have h20 := three_distinct (f 32) (f 11) (f 6) (hf 20)
  let x := (((((((port 4 (f 15)) ^^^ (port 0 (f 1))) ^^^ (port 2 (f 7))) ^^^ (((port 2 (f 8)) ^^^ (port 0 (f 2))) ^^^ (port 4 (f 16)))) ^^^ ((port 4 (f 17)) ^^^ (port 2 (f 9)))) ^^^ (port 0 (f 0))) ^^^ (port 3 (f 12)))
  let y := ((((((port 3 (f 13)) ^^^ (port 1 (f 5))) ^^^ (port 2 (f 10))) ^^^ (((port 2 (f 11)) ^^^ (port 1 (f 6))) ^^^ (port 3 (f 14)))) ^^^ (port 1 (f 4))) ^^^ (port 0 (f 3)))
  have ha : Flows a (f 19) x := (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 4 (f 15)) (Flows.leaf 0 (f 1)) h10.1 h10.2.1 h10.2.2) (Flows.leaf 2 (f 7)) h9.1 h9.2.1 h9.2.2) (Flows.fork (Flows.fork (Flows.leaf 2 (f 8)) (Flows.leaf 0 (f 2)) h12.1 h12.2.1 h12.2.2) (Flows.leaf 4 (f 16)) h11.1 h11.2.1 h11.2.2) h8.1 h8.2.1 h8.2.2) (Flows.fork (Flows.leaf 4 (f 17)) (Flows.leaf 2 (f 9)) h13.1 h13.2.1 h13.2.2) h7.1 h7.2.1 h7.2.2) (Flows.leaf 0 (f 0)) h6.1 h6.2.1 h6.2.2) (Flows.leaf 3 (f 12)) h5.1 h5.2.1 h5.2.2)
  have hb : Flows b (f 19) y := (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.fork (Flows.leaf 3 (f 13)) (Flows.leaf 1 (f 5)) h18.1 h18.2.1 h18.2.2) (Flows.leaf 2 (f 10)) h17.1 h17.2.1 h17.2.2) (Flows.fork (Flows.fork (Flows.leaf 2 (f 11)) (Flows.leaf 1 (f 6)) h20.1 h20.2.1 h20.2.2) (Flows.leaf 3 (f 14)) h19.1 h19.2.1 h19.2.2) h16.1 h16.2.1 h16.2.2) (Flows.leaf 1 (f 4)) h15.1 h15.2.1 h15.2.2) (Flows.leaf 0 (f 3)) h14.1 h14.2.1 h14.2.2)
  have z0 := packed_zero 0 (cs := [f 1,f 2,f 0,f 3]) (hf 0)
  have z1 := packed_zero 1 (cs := [f 5,f 6,f 4]) (hf 1)
  have z2 := packed_zero 2 (cs := [f 7,f 8,f 9,f 10,f 11]) (hf 2)
  have z3 := packed_zero 3 (cs := [f 12,f 13,f 14]) (hf 3)
  have z4 := packed_zero 4 (cs := [f 15,f 16,f 17]) (hf 4)
  have eq : x ^^^ y = 0 := calc
    _ = (packed 0 [f 1,f 2,f 0,f 3]) ^^^ (packed 1 [f 5,f 6,f 4]) ^^^ (packed 2 [f 7,f 8,f 9,f 10,f 11]) ^^^ (packed 3 [f 12,f 13,f 14]) ^^^ (packed 4 [f 15,f 16,f 17]) := by dsimp [x,y,packed]; simp only [BitVec.xor_zero]; ac_rfl
    _ = 0 := by rw [z0,z1,z2,z3,z4]; decide
  exact literal_no_flow ⟨f 19,x,ha,((BitVec.xor_eq_zero_iff.mp eq).symm ▸ hb)⟩
#print axioms literal_graph_noflow
end LiteralThree
