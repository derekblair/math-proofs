import Init
namespace MathProofs.Research.MajorityRuns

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
theorem exact_fixture :
    exts.length=49 ∧ strictMajority=true ∧
    (List.range 5).map (count minority) = [19,12,15,22,21] ∧
    (List.range 5).map (count unmatched) = [15,25,23,12,16] ∧
    samples.all exts.contains=true ∧
    (List.range 5).map (fun i => samples.foldl (fun a p => a+term p i) 0) =
      [1,1,3,1,1] := by decide +kernel
#print axioms dominated_jump_impossible
#print axioms exact_fixture
end MathProofs.Research.MajorityRuns
