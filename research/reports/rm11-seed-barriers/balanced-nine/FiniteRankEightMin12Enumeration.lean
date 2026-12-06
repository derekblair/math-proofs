import Lean

namespace RankEightMin12

def base : Nat := 200181732361327833845671480482142263702
def zeroMask : Nat := 1443542211598334502133646715984544800
def lowMask : Nat := 9924704565367446600406240840892640416
def targetMask : Nat := 191450369767897373613931239339664081174

def directions : List Nat := [1251039227824889219802411216510382080, 136113985259130076561266705942938910720, 21189440209971810257471864226107621376, 100046702480429913870353616379872573576, 132110602157309519137789465348711424160, 139835880418700190424601268633018063360, 140348834702806364102887276426699603968, 136112946789502895391613232204044304384, 5249492238738637116008419383878627520, 269983210655194494577591297146670080, 1050628817706237700312180892368896, 21184894512645036648159572443980103680]
def qMask (a : Nat) : Nat :=
  directions.zipIdx.foldl (fun x (v,i) => if a.testBit i then x ^^^ v else x) base
def nibbleWeight (v : Nat) : Nat := (4841987667533046032 >>> (4 * v)) % 16

theorem nibbleWeightChecked :
    (List.range 16).all (fun v => nibbleWeight v == (List.range 4).countP v.testBit) = true := by decide

def popChunks : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => nibbleWeight (n % 16) + popChunks fuel (n / 16)

def pop (x : Nat) : Nat := popChunks 32 x
def stats (a : Nat) : Nat × Nat × Nat :=
  let q := qMask a
  (pop q, pop (q &&& zeroMask), pop ((q ^^^ lowMask) &&& lowMask))
def candidates : List Nat := [216,295,1728,2705,3152,3592,3793,3828,4050]
def passes (a : Nat) : Bool :=
  let (w,p,n) := stats a
  w % 2 == 0 && decide (58 + w / 2 ≤ 3*p + n)
def outcome (a : Nat) : Bool :=
  passes a == candidates.contains a
def block (b : Nat) : Bool := (List.range 64).all (fun i => outcome (64*b+i))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem firstBlock : block 0 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem selectedStats :
    candidates.all (fun a => stats a == (56,16,40)) = true := by decide

#print axioms firstBlock
#print axioms selectedStats

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_1 : block 1 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_2 : block 2 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_3 : block 3 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_4 : block 4 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_5 : block 5 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_6 : block 6 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_7 : block 7 = true := by decide
#print axioms block_7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_8 : block 8 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_9 : block 9 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_10 : block 10 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_11 : block 11 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_12 : block 12 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_13 : block 13 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_14 : block 14 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_15 : block 15 = true := by decide
#print axioms block_15

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_16 : block 16 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_17 : block 17 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_18 : block 18 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_19 : block 19 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_20 : block 20 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_21 : block 21 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_22 : block 22 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_23 : block 23 = true := by decide
#print axioms block_23

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_24 : block 24 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_25 : block 25 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_26 : block 26 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_27 : block 27 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_28 : block 28 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_29 : block 29 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_30 : block 30 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_31 : block 31 = true := by decide
#print axioms block_31

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_32 : block 32 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_33 : block 33 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_34 : block 34 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_35 : block 35 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_36 : block 36 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_37 : block 37 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_38 : block 38 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_39 : block 39 = true := by decide
#print axioms block_39

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_40 : block 40 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_41 : block 41 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_42 : block 42 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_43 : block 43 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_44 : block 44 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_45 : block 45 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_46 : block 46 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_47 : block 47 = true := by decide
#print axioms block_47

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_48 : block 48 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_49 : block 49 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_50 : block 50 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_51 : block 51 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_52 : block 52 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_53 : block 53 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_54 : block 54 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_55 : block 55 = true := by decide
#print axioms block_55

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_56 : block 56 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_57 : block 57 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_58 : block 58 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_59 : block 59 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_60 : block 60 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_61 : block 61 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_62 : block 62 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block_63 : block 63 = true := by decide

def walSign (x y : Nat) : Int :=
  if (x.testBit 0 && y.testBit 0) != (x.testBit 1 && y.testBit 1) then -1 else 1

def initialValues (q : Nat) (y : Nat) : Int :=
  if y == 0 then 19
  else if q.testBit y then (if zeroMask.testBit y then 7 else -1)
  else if lowMask.testBit y then -5 else 3

def inverseBase (q x : Nat) : Int :=
  ((List.range 128).map (fun y => initialValues q y * walSign x y)).sum

def rejected (a : Nat) : Bool :=
  let q := qMask a
  let choices := (List.range 128).filter fun y => lowMask.testBit y && !(q.testBit y)
  let vx := ([1,2,3] : List Nat).map fun x => (x,inverseBase q x)
  choices.all fun y => choices.all fun z =>
    if decide (y < z) then
      vx.any fun (x,v) =>
        let r := v + 8*(walSign x y + walSign x z)
        !(r == 0 || r == 128)
    else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem inverseFailure : candidates.all rejected = true := by decide

#print axioms block_63
#print axioms inverseFailure
#print axioms nibbleWeightChecked

end RankEightMin12
