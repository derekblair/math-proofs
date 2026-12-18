import Lean
namespace CutTenProjection
def lowParity (t x : Nat) : Nat :=
  ((((t &&& x) / 4) % 2) + (((t &&& x) / 2) % 2) + ((t &&& x) % 2)) % 2

def numerator (n mask x : Nat) : Int :=
  21 + ((List.range (n-1)).map fun i =>
    if ((mask / 2^i) % 2 + lowParity (i+1) x) % 2 = 0 then (1:Int) else -1).sum

theorem noThreeDimProjection :
    (List.range 128).all (fun m =>
      (List.range 8).any (fun x => numerator 8 m x % 8 != 0)) = true := by decide

def allIntegral (n m : Nat) : Bool :=
  (List.range n).all fun x => numerator n m x % (n : Int) == 0

theorem twoDimProjectionCounts :
    (List.range 8).all (fun m => !allIntegral 4 m ||
      ((((List.range 4).filter fun x => numerator 4 m x == 20).length == 3) &&
       (((List.range 4).filter fun x => numerator 4 m x == 24).length == 1))) = true := by decide

def liftV (a b c d : Int) (z : Nat) : Int :=
  a + (if z % 2 = 0 then b else -b) + (if (z/2)%2 = 0 then c else -c) +
  (if ((z%2)+((z/2)%2))%2 = 0 then d else -d)

def boundThree (a b c d : Int) : Bool :=
  (List.range 4).all fun z => Int.natAbs (liftV a b c d z) <= 3

theorem extremeSlice :
  ([-3,1,5]:List Int).all (fun a => ([-3,1,5]:List Int).all (fun b =>
     ([-3,1,5]:List Int).all (fun c =>
       ([-6,-4,-2,0,2,4,6]:List Int).all (fun d =>
          !boundThree a b c d ||
          ((a==1) && (b==1) && (c==1) && ((d == -2) || (d==0) || (d==2))))))) = true := by decide

#print axioms extremeSlice
#print axioms noThreeDimProjection
#print axioms twoDimProjectionCounts
end CutTenProjection
