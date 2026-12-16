import Lean
namespace ProtectedArcs

abbrev Edge := Nat × Nat
def same (a b c d : Nat) : Bool := (a==c && b==d) || (a==d && b==c)
def lookup (F : List Edge) (a b : Nat) : Bool := F.any (fun (c,d) => same a b c d)

def matchCheck (A : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _::_ => false
  | r+1, a::rest => rest.any (fun b => A a b && matchCheck A r (rest.erase b))

def MatchExists (A : Nat → Nat → Bool) : Nat → List Nat → Prop
  | _, [] => True
  | 0, _::_ => False
  | r+1, a::rest => ∃ b ∈ rest, A a b = true ∧ MatchExists A r (rest.erase b)

theorem match_complete (A : Nat→Nat→Bool) : (n : Nat) → (xs : List Nat) →
    MatchExists A n xs → matchCheck A n xs = true
  | n, [], _ => by cases n <;> rfl
  | 0, _::_, h => h.elim
  | n+1, a::rest, h => by
    rcases h with ⟨b,hb,ha,hh⟩
    simp only [matchCheck,List.any_eq_true]
    refine ⟨b,hb,?_⟩
    have t := match_complete A n (rest.erase b) hh
    simp [ha,t]

def interval (i j : Nat) : List Nat := (List.range (j+1-i)).map (i+·)
def allV : List Nat := List.range 12

def singleScan (F : List Edge) : Bool :=
  allV.all fun i => allV.all fun j => if i<j then !(matchCheck (lookup F) 12 (interval i j)) else true

def dualScan (F : List Edge) : Bool :=
  allV.all fun i => allV.all fun j => allV.all fun k => allV.all fun l =>
    if i<j && j<k && k<l then
      let color v := if v≤j then (v-i)%2 else (j-i+(v-k))%2
      let g a b := (lookup F a b) && (color a != color b) &&
        !(same a b j k || same a b l i)
      !(matchCheck g 12 (interval i j ++ interval k l))
    else true

def red : List Edge := allV.map fun u => (u,(u+1)%12)
def blueA : List Edge :=
  [(0,2),(2,4),(4,0),(6,8),(8,10),(10,6),(1,5),(5,9),(9,3),(3,11),(11,7),(7,1)]
def blueB : List Edge :=
  [(6,10),(10,2),(2,6),(8,4),(4,0),(0,8),(5,7),(7,9),(9,11),(11,1),(1,3),(3,5)]

def switches (blue : List Edge) (w : List Nat) (X Y : List Edge) : Bool :=
  let cycles := allV.map (fun i => (w[i]!,w[(i+1)%12]!))
  (w.length==12) && decide w.Nodup && w.all (·<12) && lookup cycles 0 11 &&
    cycles.all (fun (a,b) => lookup red a b || lookup blue a b) &&
    (red.filter (fun (a,b) => !(lookup cycles a b)) == X) &&
    (blue.filter (fun (a,b) => lookup cycles a b) == Y)

set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem single_interval_obstruction : singleScan blueA = true := by decide +kernel
theorem two_arc_obstruction : dualScan blueB = true := by decide +kernel

theorem positive_edge_preserving_A :
    switches blueA [0,11,10,9,8,7,6,5,1,2,3,4]
     [(0,1),(4,5)] [(4,0),(1,5)] = true := by decide +kernel
theorem positive_edge_preserving_B :
    switches blueB [0,11,10,9,8,7,5,6,2,1,3,4]
     [(0,1),(2,3),(4,5),(6,7)] [(2,6),(4,0),(5,7),(1,3)] = true := by decide +kernel

def blueC : List Edge :=
  [(8,2),(2,4),(4,8),(6,12),(12,10),(10,14),(14,0),(0,6),
   (5,7),(7,11),(11,3),(3,13),(13,1),(1,9),(9,15),(15,5)]

def range16 : List Nat := List.range 16
def redC : List Edge := range16.map (fun u => (u,(u+1)%16))
def singleScanC : Bool := range16.all fun i => range16.all fun j =>
  if i<j then !(matchCheck (lookup blueC) 16 (interval i j)) else true

def dualScanC : Bool :=
  range16.all fun i => range16.all fun j => range16.all fun k => range16.all fun l =>
    if i<j && j<k && k<l then
      let color v := if v≤j then (v-i)%2 else (j-i+(v-k))%2
      let g a b := (lookup blueC a b) && (color a != color b) &&
        !(same a b j k || same a b l i)
      !(matchCheck g 16 (interval i j ++ interval k l))
    else true

def routeC : List Nat := [0,15,14,13,12,11,10,9,1,2,3,4,8,7,5,6]

def agreesC : Bool :=
  let E := range16.map (fun i => (routeC[i]!,routeC[(i+1)%16]!))
  decide routeC.Nodup && routeC.all (·<16) && lookup E 0 15 &&
  E.all (fun (u,v) => lookup redC u v || lookup blueC u v) &&
  (redC.filter (fun (u,v) => !(lookup E u v))) == [(0,1),(4,5),(6,7),(8,9)] &&
  (blueC.filter (fun (u,v) => lookup E u v)) == [(4,8),(0,6),(5,7),(1,9)]

theorem neither_local_route_C : singleScanC = true ∧ dualScanC = true := by decide +kernel
theorem simple_switch_C : agreesC = true := by decide +kernel

#print axioms neither_local_route_C
#print axioms simple_switch_C

#print axioms match_complete
#print axioms single_interval_obstruction
#print axioms two_arc_obstruction
#print axioms positive_edge_preserving_B
end ProtectedArcs
