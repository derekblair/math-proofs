import Lean

namespace CutTwelvePinsCertificate

def chi (x y : Nat) : Int :=
  let n := x &&& y
  let n := Nat.xor n (n >>> 4)
  let n := Nat.xor n (n >>> 2)
  if (Nat.xor n (n >>> 1)).testBit 0 then -1 else 1

def chart : Array Int := #[0, 1, 0, 1, 0, 1, -1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, 0, -1, 0, 1, 1, 1, 0, -1, 1, -1, 1, -1, 1, 0, 0, 1, -1, 1, -1, 1, 1, -1, 1, 0, -1, 0, -1, 1, 0, 0, 1, 1, 1, 1, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 0, 1, 1, 1, 1, -1, 1]

def spectrum : Array Int := #[15, -9, 3, 3, 3, 3, -1, -9, -15, -15, -3, -3, -3, -3, 9, 9, -9, -9, -1, -9, -1, -9, -1, -1, -7, 9, 9, 9, 9, 9, -7, -7, 15, 15, 15, -9, 15, -9, -9, -9, 9, 9, -15, -15, -15, -15, 9, -7, 15, -9, 3, 3, 3, 3, -1, -9, -15, -15, -3, -3, -3, -3, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 9, -15, 9, 9, 9, 9, -15, 9, -9, -9, 3, 3, 3, 3, -1, 15, -3, -3, 9, -15, 9, -15, -3, -3, 15, -1, 3, 3, 3, 3, -9, -9, -3, -3, -15, 9, -15, 9, -3, -3, 3, 3, 3, 3, 3, 3, 3, 3, 9, -15, 9, 9, 9, 9, -15, 9]

def wht : Nat → List Int → List Int
  | 0, v => v
  | n + 1, v =>
    let h := 2^n
    let l := v.take h
    let r := v.drop h
    wht n (l.zipWith (· + ·) r) ++ wht n (l.zipWith (· - ·) r)

def palette (x : Int) : Bool := x == 6 || x == -2 || x == -10 || x == -18

def value (f : List (Nat × Int)) (y : Nat) : Int :=
  spectrum[y]! - 3 * (f.map (fun (x,s) => s * chi x y)).sum

def failsPin (f : List (Nat × Int)) (x : Nat) : Prop :=
  chart[x]! = 0 ∧ f.any (fun w => w.1 == x && (w.2 == 1 || w.2 == -1)) = true ∧
  ((List.range 128).map (fun y => (if palette (value f y) then 1 else -1) * chi x y)).sum = (0 : Int)

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem spectrumCheck :
    wht 7 chart.toList = spectrum.toList := by
  decide

theorem row00 : failsPin [(18, 1), (21, -1), (30, -1), (35, 1), (50, -1)] 21 := by
  unfold failsPin
  decide

theorem row01 : failsPin [(18, 1), (21, 1), (30, -1), (35, -1), (50, -1)] 21 := by
  unfold failsPin
  decide

theorem row02 : failsPin [(19, 1), (37, -1), (39, -1), (42, -1), (51, 1)] 19 := by
  unfold failsPin
  decide

theorem row03 : failsPin [(19, -1), (37, 1), (39, -1), (42, -1), (51, 1)] 19 := by
  unfold failsPin
  decide

theorem row04 : failsPin [(18, 1), (22, 1), (29, -1), (43, 1), (58, 1)] 29 := by
  unfold failsPin
  decide

theorem row05 : failsPin [(18, 1), (22, 1), (29, 1), (43, -1), (58, 1)] 29 := by
  unfold failsPin
  decide

theorem row06 : failsPin [(19, 1), (34, -1), (37, -1), (46, 1), (50, -1)] 19 := by
  unfold failsPin
  decide

theorem row07 : failsPin [(19, -1), (34, -1), (37, 1), (46, 1), (50, -1)] 19 := by
  unfold failsPin
  decide

theorem row08 : failsPin [(7, -1), (18, 1), (22, 1), (49, 1), (58, 1)] 7 := by
  unfold failsPin
  decide

theorem row09 : failsPin [(7, -1), (34, -1), (38, -1), (49, 1), (58, 1)] 7 := by
  unfold failsPin
  decide

theorem row10 : failsPin [(7, 1), (18, 1), (22, 1), (49, -1), (58, 1)] 7 := by
  unfold failsPin
  decide

theorem row11 : failsPin [(7, 1), (34, -1), (38, -1), (49, -1), (58, 1)] 7 := by
  unfold failsPin
  decide

theorem row12 : failsPin [(15, -1), (18, 1), (30, -1), (50, -1), (57, 1)] 15 := by
  unfold failsPin
  decide

theorem row13 : failsPin [(15, -1), (34, -1), (46, 1), (50, -1), (57, 1)] 15 := by
  unfold failsPin
  decide

theorem row14 : failsPin [(15, 1), (18, 1), (30, -1), (50, -1), (57, -1)] 15 := by
  unfold failsPin
  decide

theorem row15 : failsPin [(15, 1), (34, -1), (46, 1), (50, -1), (57, -1)] 15 := by
  unfold failsPin
  decide

theorem row16 : failsPin [(0, -1), (22, 1), (31, -1), (58, 1), (59, -1)] 0 := by
  unfold failsPin
  decide

theorem row17 : failsPin [(0, -1), (38, -1), (47, 1), (58, 1), (59, -1)] 0 := by
  unfold failsPin
  decide

theorem row18 : failsPin [(19, 1), (38, -1), (45, 1), (65, 1), (81, 1)] 19 := by
  unfold failsPin
  decide

theorem row19 : failsPin [(19, -1), (38, -1), (45, -1), (65, 1), (81, 1)] 19 := by
  unfold failsPin
  decide

theorem row20 : failsPin [(19, 1), (30, -1), (45, 1), (65, 1), (105, 1)] 19 := by
  unfold failsPin
  decide

theorem row21 : failsPin [(19, -1), (30, -1), (45, -1), (65, 1), (105, 1)] 19 := by
  unfold failsPin
  decide

theorem row22 : failsPin [(19, 1), (45, 1), (60, 1), (67, -1), (73, 1)] 19 := by
  unfold failsPin
  decide

theorem row23 : failsPin [(19, -1), (45, -1), (60, 1), (67, -1), (73, 1)] 19 := by
  unfold failsPin
  decide

theorem row24 : failsPin [(19, 1), (45, 1), (50, -1), (73, 1), (77, 1)] 19 := by
  unfold failsPin
  decide

theorem row25 : failsPin [(19, -1), (45, -1), (50, -1), (73, 1), (77, 1)] 19 := by
  unfold failsPin
  decide

theorem row26 : failsPin [(1, 1), (82, 1), (86, 1), (97, -1), (108, 1)] 82 := by
  unfold failsPin
  decide

theorem row27 : failsPin [(1, 1), (82, -1), (86, 1), (97, -1), (108, -1)] 82 := by
  unfold failsPin
  decide

theorem row28 : failsPin [(9, 1), (67, -1), (92, 1), (98, 1), (124, 1)] 92 := by
  unfold failsPin
  decide

theorem row29 : failsPin [(9, 1), (67, -1), (92, -1), (98, -1), (124, 1)] 92 := by
  unfold failsPin
  decide

theorem row30 : failsPin [(1, 1), (81, 1), (90, 1), (100, 1), (102, -1)] 90 := by
  unfold failsPin
  decide

theorem row31 : failsPin [(9, 1), (75, 1), (90, 1), (100, 1), (116, -1)] 90 := by
  unfold failsPin
  decide

theorem row32 : failsPin [(1, 1), (81, 1), (90, -1), (100, -1), (102, -1)] 90 := by
  unfold failsPin
  decide

theorem row33 : failsPin [(9, 1), (75, 1), (90, -1), (100, -1), (116, -1)] 90 := by
  unfold failsPin
  decide

#print axioms spectrumCheck
#print axioms row00
#print axioms row01
#print axioms row02
#print axioms row03
#print axioms row04
#print axioms row05
#print axioms row06
#print axioms row07
#print axioms row08
#print axioms row09
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
#print axioms row23
#print axioms row24
#print axioms row25
#print axioms row26
#print axioms row27
#print axioms row28
#print axioms row29
#print axioms row30
#print axioms row31
#print axioms row32
#print axioms row33
end CutTwelvePinsCertificate
