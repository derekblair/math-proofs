import Init
namespace MathProofs.Research.DirectedBlockers

theorem dominated_jump_impossible (N a b : Nat)
    (ha : 3*a < N) (hb : 3*b < N) (h : N ≤ 2*a+b) : False := by omega

def vs := List.range 7
def suc : List Nat := [116,104,96,64,0,64,0]
def rel (a b : Nat) : Bool := (suc[a]?.getD 0).testBit b
def before (p : List Nat) (a b : Nat) : Bool := p.idxOf a < p.idxOf b
def respects (p : List Nat) : Bool :=
  vs.all (fun a => vs.all (fun b => !rel a b || before p a b))
def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, rem => rem.flatMap (fun x =>
      if rem.any (fun y => rel y x) then []
      else (orders k (rem.filter (· != x))).map (x :: ·))
def exts := orders 7 vs
def swapAt (p : List Nat) (a b : Nat) :=
  p.map (fun v => if v == a then b else if v == b then a else v)
def minority (p : List Nat) (i : Nat) : Bool := before p (i+1) i
def unmatched (p : List Nat) (i : Nat) : Bool :=
   before p i (i+1) && !respects (swapAt p i (i+1))
def count (f : List Nat → Nat → Bool) (i : Nat) := (exts.filter (f · i)).length
def term (p : List Nat) (i : Nat) : Int :=
  (if unmatched p i then 1 else 0) - (if minority p i then 1 else 0)
def samples : List (List Nat) :=
  [[1,0,2,5,3,6,4],[0,2,1,5,3,6,4],[0,4,1,2,5,3,6],[0,4,1,2,5,3,6],[1,3,0,4,2,5,6]]
def pairs := vs.flatMap (fun a => (vs.drop (a+1)).map (a, ·))
def strictMajority := pairs.all (fun (a,b) =>
  exts.length < 2*(exts.filter (before · a b)).length)
set_option maxRecDepth 15000
set_option maxHeartbeats 50000000
def choices : List Nat := [2,3,4]
def score (p : List Nat) := (choices.filter (minority p)).length
def legalArc (p q : List Nat) : Bool :=
  choices.any (fun i => before p i (i+1) && swapAt p i (i+1) == q && exts.contains q)
def chains : List (List (List Nat)) :=
 [[[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6]],
  [[1,0,2,3,4,5,6],[1,0,3,2,4,5,6],[1,0,3,2,5,4,6]],
  [[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,2,1,5,3,4,6],[0,2,1,5,4,3,6]]]
def starts := chains.map (fun p => p.head!)
def ends := chains.map (fun p => p.getLast!)

theorem finite_deficit_certificate :
    (exts.filter (fun p => score p == 0)).length = 3 ∧
    starts.eraseDups.length = 3 ∧ ends.eraseDups.length = 3 ∧
    starts.all (fun p => exts.contains p && score p == 0) = true ∧
    ends.all (fun p => 2 ≤ score p) = true ∧
    chains.all (fun p => (p.zip p.tail).all (fun (a,b) => legalArc a b)) = true := by decide +kernel

#print axioms finite_deficit_certificate
end MathProofs.Research.DirectedBlockers
