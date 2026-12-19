import MathProofs.Erdos151.RamseyRemaining

/-! Further frozen checks on the 129-edge base. The added pairs are
explicit, so each certificate can be checked without any graph files. -/
namespace Erdos151

def moreEdges34 (F : List (Fin 34 × Fin 34)) (x y : Fin 34) : Bool :=
  bitGraph 34 base34 x y || F.contains (x,y) || F.contains (y,x)

def additions34 : List (List (Fin 34 × Fin 34) × ExtensionCert 34 6) :=
  [([(1,4),(13,16)],
    ⟨fun i => ([(2,18),(5,18),(11,19),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 15 25,
      .eight 4 1 [2,3,6,9,11,16,23,27],
      .eight 1 0 [1,14,15,19,20,21,25,32],
      .eight 2 1 [1,10,14,15,16,21,31,32],
      .eight 2 0 [1,5,7,13,15,17,21,26],
      .eight 2 1 [1,2,6,9,14,16,21,27]]⟩),
   ([(1,4),(11,19)],
    ⟨fun i => ([(13,16),(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 15 25,
      .eight 4 2 [2,3,6,9,11,16,23,27],
      .eight 2 1 [1,14,15,19,20,21,25,32],
      .eight 1 0 [3,5,7,11,12,20,25,26],
      .eight 1 0 [3,5,7,12,19,20,21,25],
      .eight 3 0 [4,5,8,11,18,24,29,30]]⟩),
   ([(1,4),(7,23)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .pair 15 25,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 1 [2,4,8,11,18,24,29,30]]⟩),
   ([(1,4),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   ([(1,7),(4,23)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .pair 15 25,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 1 [2,4,8,11,18,24,29,30]]⟩),
   ([(1,7),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .pair 4 23,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 1 [2,4,8,11,18,24,29,30]]⟩),
   ([(11,16),(15,25)],
    ⟨fun i => ([(1,4),(1,7),(2,18),(5,18),(2,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,
      .pair 5 21,
      .pair 4 23,
      .eight 1 0 [0,2,6,9,11,18,23,30],
      .eight 2 0 [5,7,13,15,17,21,22,26]]⟩),
   ([(1,4),(13,16),(15,25)],
    ⟨fun i => ([(2,18),(5,18),(11,19),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.eight 5 4 [2,4,8,14,16,18,24,29],
      .eight 5 0 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(11,19),(15,25)],
    ⟨fun i => ([(13,16),(2,18),(5,18),(2,21),(5,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.eight 5 4 [2,4,8,14,16,18,24,29],
      .eight 5 1 [1,3,5,19,20,21,25,32]]⟩),
   ([(1,4),(7,23),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 1 [2,4,8,11,18,24,29,30]]⟩),
   ([(1,7),(4,23),(15,25)],
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,
      .pair 5 21,
      .eight 1 0 [0,5,7,12,19,20,21,25],
      .eight 4 1 [2,4,8,11,18,24,29,30]]⟩)]

def more34 : List ((Fin 34 → Fin 34 → Bool) × ExtensionCert 34 6) :=
  additions34.map fun c => (moreEdges34 c.1,c.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem check_more34 : more34.all (fun c => checkExtension c.1 c.2 false) = true := by
  decide +kernel

theorem reject_more34 {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (inside : Listed more34 X) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    obtain ⟨c,m,p,copy⟩ := inside
    exact (no_labels (List.all_eq_true.mp check_more34 c m) (rules_of_layer ok copy)).elim

end Erdos151
