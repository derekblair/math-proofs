import Mathlib

namespace MarkedAdjacency

def n : Nat := 7
def red : List Nat := List.range n
def blue : List Nat := [0,3,1,6,4,2,5]
def marks : List (Nat × Nat) := [(0,1),(1,2),(4,5)]

def pairs (x : List Nat) : List (Nat × Nat) :=
  x.zip (x.drop 1 ++ x.take 1)

def has (E : List (Nat × Nat)) (a b : Nat) : Bool :=
  E.contains (a,b) || E.contains (b,a)

def edge (a b : Nat) : Bool := has (pairs red ++ pairs blue) a b

def kept (l : List Nat) : Bool := marks.all (fun e => has (pairs l) e.1 e.2)

def sameEdges (l : List Nat) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b =>
    has (pairs l) a b == has (pairs red) a b

def tailWalk (first : Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0, prev, _ => if edge prev first then [[]] else []
  | k+1, prev, seen =>
      (List.range n).flatMap fun v =>
        if seen.contains v || !(edge prev v) then []
        else (tailWalk first k v (v :: seen)).map (List.cons v)

def eligible (first : Nat) : Nat → List Nat → List Nat → Prop
  | prev, _, [] => edge prev first = true
  | prev, seen, v :: vs =>
      v < n ∧ v ∉ seen ∧ edge prev v = true ∧ eligible first v (v :: seen) vs

theorem complete (first : Nat) (xs : List Nat) (prev : Nat) (seen : List Nat)
    (h : eligible first prev seen xs) : xs ∈ tailWalk first xs.length prev seen := by
  induction xs generalizing prev seen with
  | nil =>
    simp only [eligible] at h
    simp [tailWalk, h]
  | cons v vs ih =>
    rcases h with ⟨hv, hf, he, ht⟩
    simp only [List.length_cons, tailWalk, List.mem_flatMap]
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    have b : seen.contains v = false := by simpa using hf
    simpa [b, he, hf] using ih v (v :: seen) ht

def candidates : List (List Nat) :=
  (List.range n).flatMap fun a =>
    (tailWalk a (n-1) a [a]).map (List.cons a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem calculation :
    (candidates.filter kept).length = 2*n ∧
      ((candidates.filter kept).all sameEdges) = true := by decide

/-- Every cyclic Hamilton listing of the displayed union through the three
marked edges has exactly the red edge set. There is no anchored-orientation
assumption. -/
theorem no_other (a : Nat) (t : List Nat) (ha : a < n)
    (hl : t.length = n-1) (he : eligible a a [a] t)
    (hm : kept (a :: t) = true) :
    sameEdges (a :: t) = true := by
  have ht := complete a t a [a] he
  rw [hl] at ht
  have hc : a::t ∈ candidates := by
    unfold candidates
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  have hf : a::t ∈ candidates.filter kept := List.mem_filter.mpr ⟨hc, hm⟩
  exact (List.all_eq_true.mp calculation.2) _ hf

def spanningListing (l : List Nat) : Prop :=
  l.Nodup ∧ l.length = n ∧ ∀ v ∈ l, v < n

theorem red_blue :
    spanningListing red ∧ spanningListing blue ∧
    (pairs blue).all (fun e => !(has (pairs red) e.1 e.2)) = true ∧ kept red = true := by
  unfold spanningListing
  decide

theorem witnessEdgeEquality (a : Nat) (t : List Nat) (ha : a < n)
    (hl : t.length = n-1) (he : eligible a a [a] t) (hm : kept (a::t) = true)
    (u v : Nat) (hu : u < n) (hv : v < n) :
    has (pairs (a::t)) u v = has (pairs red) u v := by
  have h := no_other a t ha hl he hm
  unfold sameEdges at h
  have h1 := (List.all_eq_true.mp h) u (List.mem_range.mpr hu)
  exact beq_iff_eq.mp ((List.all_eq_true.mp h1) v (List.mem_range.mpr hv))

/-- A direct second enumerator for the small-order minimality and classification.
The anchor at vertex zero only removes duplicates; all blue cyclic orders
rooted there are included up to reversal. -/
def insertion (v : Nat) : List Nat → List (List Nat)
  | [] => [[v]]
  | x::xs => (v::x::xs) :: (insertion v xs).map (List.cons x)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (perms xs).flatMap (insertion x)

def rooted (m : Nat) : List (List Nat) :=
  ((perms ((List.range m).drop 1)).filter
    (fun l => l.headD 0 < l.getLastD 0)).map (List.cons 0)

def triples (m : Nat) : List (List Nat) :=
  (List.range m).flatMap fun i =>
    (List.range m).flatMap fun j =>
      ((List.range m).filter fun k => i < j && j < k).map fun k => [i,j,k]

def oneAdjacency (m : Nat) (s : List Nat) : Bool :=
  (s.filter (fun a => s.contains ((a+1)%m))).length == 1

def counts (m : Nat) : List Nat :=
  let r := pairs (List.range m)
  let books := (rooted m).map pairs
  let tags := (triples m).filter (oneAdjacency m)
  (books.filter (fun b => b.all (fun (u,v) => !(has r u v)))).flatMap fun b =>
    let host := r ++ b
    let h := books.filter (fun c => c.all (fun (u,v) => has host u v))
    tags.map fun s => (h.filter (fun c => s.all (fun a => has c a ((a+1)%m)))).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_order_finite_check :
    ((counts 5).all fun k => k ≥ 2) = true ∧
    ((counts 6).all fun k => k ≥ 2) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_cycle_count : candidates.length = 322 := by decide

#print axioms small_order_finite_check
#print axioms full_cycle_count
#print axioms calculation
#print axioms red_blue
#print axioms witnessEdgeEquality
end MarkedAdjacency
