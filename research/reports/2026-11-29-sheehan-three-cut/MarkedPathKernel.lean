import Lean
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace MarkedPathKernel

def tri24 : List (List Nat) := [[6,18,23],[1,7,14],[8,16,20],[5,11,13],[0,12,15],[3,10,19],[4,17,22],[2,9,21]]
def tri39 : List (List Nat) := [[12,28,33],[3,13,22],[14,24,30],[11,19,21],[0,20,23],[5,18,29],[8,25,32],[4,17,31],[1,9,34],[2,26,35],[6,10,36],[7,15,37],[16,27,38]]
def rel : List (List Nat) := [[3,1,2,2,0,1,0,1],[3,1,2,2,0,1,1,1],[0,1,2,2,0,1,2,1],[1,1,2,2,0,1,2,1],[2,1,2,2,0,0,2,1],[3,1,2,2,0,0,3,1],[2,1,2,2,0,2,2,0],[3,1,2,2,0,2,3,0],[2,1,2,2,0,3,2,1],[3,1,2,2,0,3,3,1],[3,1,2,2,0,2,0,2],[3,1,2,2,0,2,1,2],[0,1,2,2,0,2,2,2],[1,1,2,2,0,2,2,2],[2,1,2,2,0,2,2,3],[3,1,2,2,0,2,3,3]]
def paths : List (List Nat) := [[0,1,9,8,7,15,14,30,29,18,19,20,21,11,10,6,5,4,3,2,26,25,24,23,22,13,12,28,27,16,17,31,32,33,34,35,36,37,38],[0,1,9,8,7,15,14,30,31,17,16,27,26,2,3,4,5,6,10,11,21,20,19,18,29,28,12,13,22,23,24,25,32,33,34,35,36,37,38],[0,1,9,10,6,5,4,3,2,26,25,24,23,22,13,12,11,21,20,19,18,29,28,27,16,17,31,30,14,15,7,8,32,33,34,35,36,37,38],[0,1,9,10,6,5,4,3,2,26,25,24,23,22,13,12,11,21,20,19,18,29,30,14,15,7,8,32,31,17,16,27,28,33,34,35,36,37,38],[0,1,9,10,6,5,4,3,2,26,25,24,23,22,13,14,30,29,28,27,16,15,7,8,32,31,17,18,19,20,21,11,12,33,34,35,36,37,38],[0,1,9,10,6,5,4,3,2,26,27,16,15,7,8,25,24,23,22,13,14,30,29,28,12,11,21,20,19,18,17,31,32,33,34,35,36,37,38],[0,1,9,8,32,31,30,14,15,7,6,10,11,21,20,19,18,17,16,27,28,29,5,4,3,2,26,25,24,23,22,13,12,33,34,35,36,37,38],[0,1,9,8,25,24,23,22,13,12,28,29,5,4,3,2,26,27,16,17,18,19,20,21,11,10,6,7,15,14,30,31,32,33,34,35,36,37,38],[0,1,9,8,32,31,17,16,27,28,29,30,14,15,7,6,10,11,21,20,19,18,5,4,3,2,26,25,24,23,22,13,12,33,34,35,36,37,38],[0,1,9,8,25,24,23,22,13,12,28,29,30,14,15,7,6,10,11,21,20,19,18,5,4,3,2,26,27,16,17,31,32,33,34,35,36,37,38],[0,1,9,8,7,15,14,30,29,5,6,10,11,21,20,19,18,17,16,27,28,12,13,22,23,24,25,26,2,3,4,31,32,33,34,35,36,37,38],[0,1,9,8,7,15,14,30,31,4,3,2,26,27,16,17,18,19,20,21,11,10,6,5,29,28,12,13,22,23,24,25,32,33,34,35,36,37,38],[0,1,9,10,6,5,29,28,27,16,17,18,19,20,21,11,12,13,22,23,24,25,26,2,3,4,31,30,14,15,7,8,32,33,34,35,36,37,38],[0,1,9,10,6,5,29,30,14,15,7,8,32,31,4,3,2,26,25,24,23,22,13,12,11,21,20,19,18,17,16,27,28,33,34,35,36,37,38],[0,1,9,10,6,5,29,28,27,16,15,7,8,32,31,30,14,13,22,23,24,25,26,2,3,4,17,18,19,20,21,11,12,33,34,35,36,37,38],[0,1,9,10,6,5,29,28,12,11,21,20,19,18,17,4,3,2,26,27,16,15,7,8,25,24,23,22,13,14,30,31,32,33,34,35,36,37,38]]
def extend (s : List Nat) : List Nat := s ++ [3,3,3,3,3]
def words4 (r : List Nat) : List (List Nat) :=
  r.flatMap fun a => r.flatMap fun b => r.flatMap fun c => r.map fun d => [a,b,c,d]
def mark (a : List Nat) : List Nat := [a[0]!,1,2,2,0,a[1]!,a[2]!,a[3]!]
def vary (s : List Nat) : List Nat := [s[0]!,s[5]!,s[6]!,s[7]!]
def allMarked : List (List Nat) := (words4 (List.range 4)).map mark
def choices : List (List Nat) := words4 [1,2,3]

def localTouch (q : Nat) (t : List Nat) (v : Nat) : Bool :=
  q != 0 && t.contains v && t[q-1]? != some v
def touched (T : List (List Nat)) (s : List Nat) (v : Nat) : Bool :=
  (T.zip s).any fun (t,q) => localTouch q t v
def evenRuns : List Bool → Bool
  | [] => true
  | false::xs => evenRuns xs
  | true::true::xs => evenRuns xs
  | true::_ => false
def feasible (n : Nat) (T : List (List Nat)) (s : List Nat) : Bool :=
  evenRuns ((List.range n).map (touched T s))
def removed : Nat → List Bool → List Nat
  | _,[] => []
  | k,true::true::xs => k::removed (k+2) xs
  | k,_::xs => removed (k+1) xs
def rm (n : Nat) (T : List (List Nat)) (s : List Nat) : List Nat :=
  removed 0 ((List.range n).map (touched T s))
def sameSet (a b : List (List Nat)) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)
def compat (s m : List Nat) : Bool :=
  (s.zip m).all fun (a,b) => a==0 || a==b

theorem rel_size : rel.length = 16 := by decide
theorem rel_distinct : rel.eraseDups.length = rel.length := by decide
theorem marked_slice_24 :
    sameSet (allMarked.filter (feasible 24 tri24)) rel = true := by decide
theorem marked_slice_39 :
    sameSet (allMarked.filter (fun s => feasible 39 tri39 (extend s))) rel = true := by decide
theorem reduced_extension_parity :
    choices.all (fun m => ((rel.filter (fun s => compat (vary s) m)).length % 2) == 0) = true := by decide

def edgeOK (T : List (List Nat)) (s R : List Nat) (u v : Nat) : Bool :=
  ((u+1==v && !R.contains u) || (v+1==u && !R.contains v)) ||
  (u != v && (T.zip s).any (fun (t,q) => localTouch q t u && localTouch q t v))
def walkOK (adj : Nat→Nat→Bool) : List Nat→Bool
  | [] => true
  | [_] => true
  | u::v::xs => adj u v && walkOK adj (v::xs)
def hamPathOK (T : List (List Nat)) (s p : List Nat) : Bool :=
  p.length==39 && p.head?==some 0 && p.getLast?==some 38 &&
    (List.range 39).all (fun v => p.contains v) && p.eraseDups.length==39 &&
    walkOK (edgeOK T s (rm 39 T s)) p

theorem all_marked_hamilton_paths :
    (rel.zip paths).all (fun (s,p) => hamPathOK tri39 (extend s) p) = true := by decide

def redAdj (n u v : Nat) : Bool := (u+1)%n==v || (v+1)%n==u
def properTriangles (n : Nat) (T : List (List Nat)) : Bool :=
  T.all (fun t => t.length==3 && t.eraseDups.length==3 &&
            t.all (fun u => t.all (fun v => u==v || !redAdj n u v))) &&
  T.flatten.length==n && T.flatten.eraseDups.length==n &&
  (List.range n).all (fun v => T.flatten.contains v)

theorem proper24 : properTriangles 24 tri24 = true := by decide
theorem proper39 : properTriangles 39 tri39 = true := by decide

def inInterval (n start len v : Nat) : Bool := ((v+n-start)%n)<len
def crosses (n start len : Nat) (t : List Nat) : Bool :=
  t.any (inInterval n start len) && t.any (fun v => !inInterval n start len v)
def noIsolatedInterval (n : Nat) (T : List (List Nat)) : Bool :=
  (List.range n).all fun a => (List.range (n-1)).all fun l => T.any (crosses n a (l+1))

theorem cyclic39_no_two_cut : noIsolatedInterval 39 tri39 = true := by decide

theorem endpoint_unmatched :
    rel.all (fun s => !touched tri39 (extend s) 0 && !touched tri39 (extend s) 38) = true := by decide

theorem product_even (a b : Nat) (h : a%2=0) : (a*b)%2=0 := by
  rw [Nat.mul_mod,h,Nat.zero_mul]

theorem multi_product_even (xs : List Nat) (a : Nat) (ha : a ∈ xs) (he : a%2=0) :
    xs.prod%2=0 := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp only [List.prod_cons]
      exact product_even a bs.prod he
    · have h := ih ht
      simp only [List.prod_cons]
      rw [Nat.mul_comm]
      exact product_even bs.prod b h

#print axioms rel_size
#print axioms rel_distinct
#print axioms marked_slice_24
#print axioms marked_slice_39
#print axioms reduced_extension_parity
#print axioms all_marked_hamilton_paths
#print axioms proper24
#print axioms proper39
#print axioms cyclic39_no_two_cut
#print axioms endpoint_unmatched
#print axioms multi_product_even

def coeffs : List Int := [1,-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
theorem reduced_counts_zero_or_two :
    choices.all (fun m =>
      let k := (rel.filter (fun s => compat (vary s) m)).length
      k==0 || k==2) = true := by decide

theorem signed_real_relation_integer :
    choices.all (fun m =>
      (((rel.zip coeffs).filter (fun (s,_) => compat (vary s) m)).map Prod.snd).sum==0) = true := by decide

theorem zeros_twos_product (xs : List Nat)
    (h : ∀ x ∈ xs, x=0 ∨ x=2) : xs.prod=0 ∨ xs.prod=2^xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rcases h a (by simp) with ha|ha
    · left
      simp [ha]
    · rcases ih (fun x hx => h x (by simp [hx])) with hb|hb
      · left
        simp [hb]
      · right
        simp [ha,hb,Nat.pow_succ,Nat.mul_comm]

#print axioms reduced_counts_zero_or_two
#print axioms signed_real_relation_integer
#print axioms zeros_twos_product
end MarkedPathKernel
