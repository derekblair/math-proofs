import Std

namespace RareFourier

abbrev Point := Int × Int
abbrev Cut := Nat × Nat
def L : Int := 512
def area (a b p : Point) : Int :=
  (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)
def dilate (p : Point) : Point := (2*L*p.1,2*L*p.2)
def insideSegment (a b p : Point) : Bool :=
  area a b p == 0 &&
    decide (min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
      min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2)

def polygon (p : Point) (vs : List Point) : Bool :=
  match vs.map dilate with
  | [] => false
  | [a] => p == a
  | [a,b] => insideSegment a b p
  | a::b::c::tl =>
    let q := a::b::c::tl
    (q.zip (b::c::(tl ++ [a]))).all (fun (x,y) => decide (area x y p ≥ 0))

def fork (p q : Point) : Point :=
  (2*p.2*q.2, p.1*q.2+p.2*q.1)

def join (d e : Cut) : Cut :=
  (min 4 (min (d.1+e.1) (1+d.2+e.2)), min 4 (min (d.2+e.2) (1+d.1+e.1)))

def hulls : List (Cut × List Point) := [
  ((0,1),[(512,512)]),
  ((1,0),[(512,-512)]),
  ((1,1),[(-512,0)]),
  ((1,2),[(-256,-128),(0,-256)]),
  ((2,1),[(-256,128),(0,256)]),
  ((2,2),[(0,0),(256,-128),(256,128)]),
  ((2,3),[(-128,64),(64,-32),(128,0),(192,160),(128,192)]),
  ((3,2),[(-128,-64),(128,-192),(192,-160),(128,0),(64,32)]),
  ((3,3),[(-192,-32),(-64,-96),(32,-48),(32,48),(-64,96),(-192,32)]),
  ((3,4),[(-112,-72),(-32,-112),(64,-64),(96,16),(16,56),(-32,32),(-96,-32)]),
  ((4,3),[(-112,72),(-96,32),(-32,-32),(16,-56),(96,-16),(64,64),(-32,112)]),
  ((4,4),[(-76,-18),(40,-76),(112,-40),(112,40),(40,76),(-76,18)])
]

def hull (d : Cut) : List Point :=
  ((hulls.find? (fun (e,_) => e == d)).map Prod.snd).getD []

theorem closed_vertex_products :
    hulls.all (fun (d,xs) => hulls.all (fun (e,ys) =>
       xs.all (fun x => ys.all (fun y => polygon (fork x y) (hull (join d e)))))) = true := by
  decide

theorem lower_and_upper :
    (hull (4,3) ++ hull (4,4)).all (fun p =>
      decide (-112 ≤ p.1 + 2*p.2 ∧ p.1 + 2*p.2 ≤ 192)) = true := by decide

example : 25*16 > 3*128 := by decide
example : 7*16 > 3*32 := by decide
#print axioms closed_vertex_products
#print axioms lower_and_upper

def robustAcross (d e : Cut) : Bool :=
  decide (1 ≤ d.1 ∧ 1 ≤ d.2 ∧ 4 ≤ d.1+e.1 ∧ 4 ≤ d.2+e.2)

theorem robust_stem_product_interval :
    hulls.all (fun (d,xs) => hulls.all (fun (e,ys) =>
       if robustAcross d e then
         xs.all (fun x => ys.all (fun y =>
            decide (-57344 ≤ x.1*y.1 ∧ x.1*y.1 ≤ 98304)))
       else true)) = true := by decide

theorem localFull :
    hulls.all (fun (d,xs) =>
       if decide (2 ≤ d.1 ∧ 2 ≤ d.2) then
         xs.all (fun x => decide (x.1 < 512 ∧
           0 < 512+x.1+2*x.2 ∧ 0 < 512+x.1-2*x.2))
       else true) = true := by decide

theorem localPartial :
    (hull (1,2)).all (fun p => decide (512+p.1-2*p.2 > 0 ∧ p.1 < 512)) = true ∧
    (hull (2,1)).all (fun p => decide (512+p.1+2*p.2 > 0 ∧ p.1 < 512)) = true := by decide

theorem compatiblePartialAtoms :
    [(1,2), (2,1)].all (fun d => hulls.all (fun (e, ys) =>
       if robustAcross d e then
         ys.all (fun y => decide (512+y.1+2*y.2 ≤ 1024 ∧ 512+y.1-2*y.2 ≤ 1024))
       else true)) = true := by decide

theorem exterior33tick :
    (hull (3,3)).all (fun p => decide (p.1 ≤ 32)) = true := by decide

example : 25*8 > 3*64 := by decide
example : 15*16 > 7*32 := by decide
example : 1*16 > 7*2 := by decide
#print axioms robust_stem_product_interval
#print axioms localFull
#print axioms localPartial
#print axioms compatiblePartialAtoms
#print axioms exterior33tick
end RareFourier
