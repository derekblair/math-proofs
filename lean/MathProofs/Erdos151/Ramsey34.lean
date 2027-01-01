import MathProofs.Erdos151.RamseyCertificate

/-! Residual graphs on 34 vertices. Input rows are adjacency masks,
bit zero first. The graph6 data and provenance are listed in VERIFY-179.
The exclusions here do not assume that the list is complete. -/
namespace Erdos151

def base34 : List ℕ :=
  [0x3c03000a, 0x40c41801, 0x442a0a0, 0xc044e001, 0xa2022c0, 0x8814244,
    0x104508130, 0x180014414, 0x90a03440, 0x194001430, 0x6a000b80, 0x8020e402,
    0x2801c302, 0x10010091c, 0x140218a8, 0x1080184c, 0x420810a1, 0x1c2084005,
    0x10238000a, 0xcc70000, 0xf1042040, 0x61040910, 0x3108004e, 0x21088122,
    0x10ef00000, 0x201070410, 0x201084245, 0x201081431, 0x20050c301, 0x200f01401,
    0x20033040a, 0x200120b88, 0x2010622c0, 0x1fe000000]

def augmented34 (i j : Fin 34) (x y : Fin 34) : Bool :=
  bitGraph 34 base34 x y || decide ((x = i ∧ y = j) ∨ (y = i ∧ x = j))


def variant34 : Option (Fin 34 × Fin 34) → Fin 34 → Fin 34 → Bool
  | none => bitGraph 34 base34
  | some (x,y) => augmented34 x y

def examples34 : List (Option (Fin 34 × Fin 34) × ExtensionCert 34 6) :=
  [(none,
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(5,18),(11,19)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 21]⟩),
   (some (1,4),
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   (some (1,7),
    ⟨fun i => ([(11,16),(13,16),(5,18),(11,19),(13,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,.pair 5 21,.pair 4 23,.pair 15 25,.eight 1 0 [0,5,7,8,15,19,20,25],.eight 4 1 [2,3,4,11,12,20,23,32]]⟩),
   (some (11,16),
    ⟨fun i => ([(1,4),(1,7),(2,18),(5,18),(2,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,.pair 5 21,.pair 4 23,.pair 15 25,.eight 1 0 [0,2,6,9,11,18,23,30],.eight 2 0 [5,7,13,15,17,21,22,26]]⟩),
   (some (13,16),
    ⟨fun i => ([(1,4),(1,7),(2,18),(5,18),(11,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   (some (2,18),
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(11,19),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 13 19,.pair 5 21,.pair 4 23,.pair 15 25,.eight 2 0 [0,6,7,9,13,19,21,25],.eight 1 0 [6,9,11,16,17,18,23,27]]⟩),
   (some (5,18),
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(11,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   (some (11,19),
    ⟨fun i => ([(1,4),(1,7),(13,16),(2,18),(5,18),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   (some (13,19),
    ⟨fun i => ([(1,4),(1,7),(11,16),(5,18),(2,21),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,.pair 5 21,.pair 4 23,.pair 15 25,.eight 1 0 [0,2,6,9,11,18,23,30],.eight 2 0 [0,5,7,12,13,21,22,25]]⟩),
   (some (2,21),
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(5,18),(11,19)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 7 23]⟩),
   (some (5,21),
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(11,19),(7,23)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,.pair 13 19,.pair 4 23,.pair 15 25,.eight 1 0 [0,2,6,11,12,18,23,30],.eight 2 0 [0,5,7,12,13,22,25,30]]⟩),
   (some (4,23),
    ⟨fun i => ([(1,7),(11,16),(13,16),(5,18),(11,19),(2,21)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 18,.pair 13 19,.pair 5 21,.pair 15 25,.eight 2 1 [0,5,7,12,19,20,21,25],.eight 2 0 [0,2,4,8,11,18,24,30]]⟩),
   (some (7,23),
    ⟨fun i => ([(1,4),(11,16),(13,16),(5,18),(11,19),(13,19)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 21]⟩),
   (some (15,25),
    ⟨fun i => ([(1,4),(1,7),(11,16),(13,16),(5,18),(11,19)] : List (Fin 34 × Fin 34))[i.val]?.getD (0,0),
     [.pair 2 21]⟩)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check34 : examples34.all (fun e => checkExtension (variant34 e.1) e.2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem check34_frozen :
    examples34.all (fun e => checkExtension (variant34 e.1) e.2 false) = true := by
  decide +kernel

end Erdos151
