import Lean

namespace RankEightMin12

def base : Nat := 200181732361327833845671480482142263702
def zeroMask : Nat := 1443542211598334502133646715984544800
def lowMask : Nat := 9924704565367446600406240840892640416
def targetMask : Nat := 191450369767897373613931239339664081174

def directions : List Nat := [1251039227824889219802411216510382080, 136113985259130076561266705942938910720, 21189440209971810257471864226107621376, 100046702480429913870353616379872573576, 132110602157309519137789465348711424160, 139835880418700190424601268633018063360, 140348834702806364102887276426699603968, 136112946789502895391613232204044304384, 5249492238738637116008419383878627520, 269983210655194494577591297146670080, 1050628817706237700312180892368896, 21184894512645036648159572443980103680]
def qMask (a : Nat) : Nat :=
  directions.zipIdx.foldl (fun x (v,i) => if a.testBit i then x ^^^ v else x) base
def pop (x : Nat) : Nat := (List.range 128).countP x.testBit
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


def short : List Nat := [0,1,2,4,8,16,32,64,124,115,86,57]
def polBase : Nat := 256638991
def polDirections : List Nat := [256638992, 58787872, 86179904, 17105024, 134807808, 134545920, 17368064, 69632, 134553600, 138493952, 21069824, 17825792]
def triples : List (Nat × Nat) :=
  (List.range 7).flatMap (fun i =>
    ((List.range 7).filter (fun j => decide (i < j))).map (fun j => (i,j)))
def monomials (y : Nat) : Nat :=
  y + ((triples.zipIdx).map (fun ((i,j),k) =>
    if y.testBit i && y.testBit j then 2^(k+7) else 0)).sum
def value (c y : Nat) : Bool :=
  (List.range 28).countP (fun j => (c.testBit j) && (monomials y).testBit j) % 2 == 1
def truth (c : Nat) : Nat :=
  ((List.range 128).map (fun y => if value c y then 2^y else 0)).sum
def shortMagnitude (y : Nat) : Nat :=
  let n := short.countP fun x =>
    (List.range 7).countP (fun j => (x.testBit j) && (y.testBit j)) % 2 == 1
  (12 - 2*n) + (2*n - 12)
def actualMask (f : Nat → Bool) : Nat :=
  (((List.range 127).map (·+1)).map (fun y => if f (shortMagnitude y) then 2^y else 0)).sum
def rowReduce (b : List Nat) (v : Nat) : List Nat :=
  let z := b.foldl (fun w u => if w.testBit u.log2 then w ^^^ u else w) v
  if z == 0 then b else b ++ [z]
def rankGF2 (rows : List Nat) : Nat := (rows.foldl rowReduce []).length

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem matrixCertificate :
  (actualMask (· == 0) == zeroMask && actualMask (fun x => decide (x ≤ 2)) == lowMask &&
    actualMask (· == 6) == targetMask &&
    (rankGF2 (((List.range 128).filter targetMask.testBit).map monomials) == 16) &&
    rankGF2 polDirections == 12 &&
    (truth polBase == base) && (polDirections.map truth == directions) &&
    ((base &&& targetMask) == targetMask) &&
    directions.all (fun x => (x &&& targetMask) == 0)) = true := by decide

#print axioms matrixCertificate

end RankEightMin12
