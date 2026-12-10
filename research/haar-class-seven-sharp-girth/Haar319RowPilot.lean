import Lean

/-! Pilot for the first-row endpoint owner certificate. It verifies only the
first 32 of 6,291,456 indexed words. The complete payload is external and untrusted. -/
namespace Haar319Row

abbrev Row := Array Nat
def modp : Nat := 251
def ws : Array Nat := #[3,5,11,17,37,67,101]

def rowMove (positive : Bool) (c : Nat) (a : Row) : Row := Id.run do
  if c = 0 then return a
  let mut r := a
  for j in [0:7] do
    let w := if c = 1 then 1 else ws[j]!
    let prev := if j = 0 then 1 else if positive then a[j-1]! else r[j-1]!
    let term := prev*w % modp
    let x := if positive then (a[j]!+term) % modp else (a[j]!+modp-term) % modp
    r := r.set! j x
  return r

def extraPorts (code prev : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let c := (prev+1+code/2^k%2)%3
    c :: extraPorts code c k

def word (i : Nat) : List Nat :=
  let c := i / 2^21
  c :: extraPorts i c 21

def endpoint (w : List Nat) : Row :=
  (w.foldl (fun (s : Bool × Row) c => (!s.1,rowMove s.1 c s.2))
    (true,Array.replicate 7 0)).2

def key (r : Row) : Nat := r.foldl (fun acc x => modp * acc + x) 0

def p64 : Nat := 18446744073709551557
def C : Nat := 6364136223846793005
def D : Nat := 1442695040888963407
def E : Nat := 123456789
def M : Nat := 6291456
def B : Nat := 2097152

def bucket (k : Nat) : Nat := ((k*C+E)%p64)%B

def slot (shift : Nat → Nat) (k : Nat) : Nat :=
  let d := shift (bucket k)
  if d ≥ 100000 then d-100000 else ((k*(C+D*d)+E)%p64)%M

def owner (shift whereAt : Nat → Nat) (k : Nat) : Nat := whereAt (slot shift k)

def pilotShift (z : Nat) : Nat :=
  if z = 55113 then 5 else
  if z = 109808 then 1 else
  if z = 201219 then 27 else
  if z = 227711 then 2 else
  if z = 374783 then 2 else
  if z = 416521 then 1 else
  if z = 464219 then 6 else
  if z = 638173 then 2 else
  if z = 678163 then 2 else
  if z = 697366 then 13 else
  if z = 707409 then 10 else
  if z = 722864 then 1 else
  if z = 840662 then 28 else
  if z = 956748 then 7 else
  if z = 966647 then 145 else
  if z = 968731 then 9 else
  if z = 970977 then 2 else
  if z = 978903 then 37 else
  if z = 1000329 then 85 else
  if z = 1014490 then 4 else
  if z = 1056597 then 170 else
  if z = 1262760 then 4 else
  if z = 1298629 then 5 else
  if z = 1359782 then 4 else
  if z = 1541474 then 1 else
  if z = 1716956 then 9 else
  if z = 1811677 then 188 else
  if z = 1913625 then 1 else
  if z = 2009009 then 22 else
  if z = 2009603 then 5 else
  if z = 2011694 then 187 else
  if z = 2046760 then 35 else
  0

def pilotSlots (z : Nat) : Nat :=
  if z = 44746 then 6 else
  if z = 716322 then 23 else
  if z = 781155 then 17 else
  if z = 1079903 then 15 else
  if z = 1124902 then 14 else
  if z = 1273028 then 4 else
  if z = 1576755 then 18 else
  if z = 1579794 then 7 else
  if z = 1853384 then 12 else
  if z = 2330220 then 2 else
  if z = 2569532 then 25 else
  if z = 2577123 then 13 else
  if z = 2583509 then 10 else
  if z = 2744981 then 30 else
  if z = 3251701 then 0 else
  if z = 3299582 then 8 else
  if z = 3626448 then 20 else
  if z = 3727621 then 27 else
  if z = 3752930 then 16 else
  if z = 3947608 then 1 else
  if z = 4037234 then 28 else
  if z = 4177233 then 11 else
  if z = 4353712 then 29 else
  if z = 4458484 then 22 else
  if z = 4705526 then 19 else
  if z = 5421454 then 24 else
  if z = 5501365 then 21 else
  if z = 5800402 then 3 else
  if z = 6071863 then 26 else
  if z = 6103927 then 9 else
  if z = 6253341 then 31 else
  if z = 6261590 then 5 else
  6291456


def check (shift whereAt : Nat → Nat) (l : List Nat) : Bool :=
  l.all (fun i => owner shift whereAt (key (endpoint (word i))) == i)

theorem check_injective (shift whereAt : Nat → Nat) (l : List Nat)
    (h : check shift whereAt l = true) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l)
    (e : key (endpoint (word a)) = key (endpoint (word b))) : a = b := by
  have f := List.all_eq_true.mp h
  have ea := beq_iff_eq.mp (f a ha)
  have eb := beq_iff_eq.mp (f b hb)
  exact ea.symm.trans ((congrArg (owner shift whereAt) e).trans eb)

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem pilot_accept : check pilotShift pilotSlots (List.range 32) = true := by decide +kernel

theorem pilot_tampered_reject :
    check pilotShift (fun z => if z = 3251701 then 1 else pilotSlots z) (List.range 32) = false := by
  decide +kernel

theorem pilot_injective {a b : Nat} (ha : a < 32) (hb : b < 32)
    (eq : key (endpoint (word a)) = key (endpoint (word b))) : a = b :=
  check_injective pilotShift pilotSlots _ pilot_accept (List.mem_range.mpr ha) (List.mem_range.mpr hb) eq

#print axioms check_injective
#print axioms pilot_accept
#print axioms pilot_tampered_reject
#print axioms pilot_injective
end Haar319Row
