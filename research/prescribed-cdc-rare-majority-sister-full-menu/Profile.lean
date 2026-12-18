import Std
namespace ExactRareProfile

def H : List Nat := [1,2,3]

def translate (P d : Nat) : Nat :=
  (List.range 4).foldl (fun u j =>
   if P.testBit j then u ||| (1 <<< (j ^^^ d)) else u) 0

def sumset (P Q : Nat) : Nat :=
  (List.range 4).foldl (fun a d =>
    if P.testBit d then a ||| translate Q d else a) 0

def O : List Nat := [1,1,1]
def M : List Nat := [2,4,8]
def A : List Nat := [12,10,6]
def B : List Nat := [14,14,14]
def C : List Nat := [13,11,7]
def F : List Nat := [15,15,15]
def allModes : List (List Nat) := [O,M,A,B,C,F]

def fork (P Q : List Nat) : List Nat :=
  H.map (fun h => H.foldl (fun a c => if h == c then a else
    a ||| sumset (P[c-1]!) (Q[(h ^^^ c)-1]!)) 0)

def verified : Bool :=
  allModes.all fun p => allModes.all fun q =>
    let c := fork p q
    allModes.contains c &&
    ((c == O) == (p == O && q == O)) &&
    ((c == M) == (p == M && q == M)) &&
    ((c == A) == ((p == O && q == M) || (p == M && q == O)))

theorem binary_model_closure : verified = true := by decide

def size (n : Nat) : Nat := ((List.range 4).filter n.testBit).length
theorem size_model :
  [A,B,C,F].all (fun l => H.all fun x =>
   size l[x-1]! >= 2 && (l[x-1]! &&& A[x-1]!) == A[x-1]!) = true := by decide
theorem sole_size_two :
  H.all (fun x => size A[x-1]! == 2 &&
                  size B[x-1]! == 3 && size C[x-1]! == 3 &&
                  size F[x-1]! == 4) = true := by decide
theorem completing_sumset :
  (List.range 16).all (fun x => (List.range 16).all fun y =>
    if size x >= 3 && size y >= 2 then sumset x y == 15 else true) = true := by decide
#print axioms binary_model_closure
#print axioms size_model
#print axioms sole_size_two
#print axioms completing_sumset

theorem rare_majority_root_predecessor :
    allModes.all (fun p => allModes.all (fun q =>
      (fork p q == C) ==
      ((p == M && (q == A || q == C)) || (q == M && (p == A || p == C))))) = true := by decide
theorem ordinary_sister_completes :
    fork C O = F ∧ fork O C = F := by decide
#print axioms rare_majority_root_predecessor
#print axioms ordinary_sister_completes
end ExactRareProfile
