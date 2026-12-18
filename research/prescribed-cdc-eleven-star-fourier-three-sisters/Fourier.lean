import Std

namespace RareFourier

abbrev Point := Int × Int
abbrev Cut := Nat × Nat
def L : Int := 128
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
  (min 3 (min (d.1+e.1) (1+d.2+e.2)), min 3 (min (d.2+e.2) (1+d.1+e.1)))

def hulls : List (Cut × List Point) := [
  ((0,1),[(128,128)]),
  ((1,0),[(128,-128)]),
  ((1,1),[(-128,0)]),
  ((1,2),[(-64,-32),(0,-64)]),
  ((2,1),[(-64,32),(0,64)]),
  ((2,2),[(0,0),(64,-32),(64,32)]),
  ((2,3),[(-32,16),(16,-8),(32,0),(48,40),(32,48)]),
  ((3,2),[(-32,-16),(32,-48),(48,-40),(32,0),(16,8)]),
  ((3,3),[(-48,-8),(-8,-28),(28,-10),(28,10),(-8,28),(-48,8)])
]

def hull (d : Cut) : List Point :=
  ((hulls.find? (fun (e,_) => e == d)).map Prod.snd).getD []

theorem closed_vertex_products :
    hulls.all (fun (d,xs) => hulls.all (fun (e,ys) =>
       xs.all (fun x => ys.all (fun y => polygon (fork x y) (hull (join d e)))))) = true := by
  decide

theorem distinct_lower_targets :
    (hull (3,3)).all (fun p => decide (p.1 ≤ 28)) = true ∧
    (hull (3,2) ++ hull (3,3)).all (fun p => decide (p.1+2*p.2 ≤ 48)) = true ∧
    (hull (2,3) ++ hull (3,3)).all (fun p => decide (p.1-2*p.2 ≤ 48)) = true := by
  decide

example : 25*8 > 3*64 := by decide
example : 21*8 > 3*32 := by decide
#print axioms closed_vertex_products
#print axioms distinct_lower_targets
end RareFourier
