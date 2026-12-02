import Mathlib

namespace MarkedFour

def blue : List Nat := [0, 2, 4, 7, 3, 8, 10, 6, 9, 1, 5]
def red : List Nat := List.range 11

def cyclePairs (l : List Nat) : List (Nat × Nat) :=
  l.zip (l.drop 1 ++ l.take 1)

def undirected (E : List (Nat × Nat)) (a b : Nat) : Bool :=
  E.contains (a,b) || E.contains (b,a)

def edge (a b : Nat) : Bool :=
  undirected (cyclePairs red ++ cyclePairs blue) a b

def kept (l : List Nat) : Bool :=
  undirected (cyclePairs l) 3 4 &&
  undirected (cyclePairs l) 6 7 &&
  undirected (cyclePairs l) 8 9

def go : Nat → Nat → List Nat → List (List Nat)
  | 0, last, _ => if edge last 0 then [[]] else []
  | k+1, last, used =>
    (List.range 11).flatMap fun v =>
      if used.contains v || !(edge last v) then []
      else (go k v (v :: used)).map (List.cons v)

def eligible : Nat → List Nat → List Nat → Prop
  | last, _, [] => edge last 0 = true
  | last, used, v :: vs =>
      v < 11 ∧ v ∉ used ∧ edge last v = true ∧ eligible v (v :: used) vs

theorem complete (l : List Nat) (last : Nat) (used : List Nat)
    (h : eligible last used l) : l ∈ go l.length last used := by
  induction l generalizing last used with
  | nil =>
    simp only [eligible] at h
    simp [go, h]
  | cons v vs ih =>
    rcases h with ⟨hv, hf, he, ht⟩
    simp only [List.length_cons, go, List.mem_flatMap]
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    have b : used.contains v = false := by simpa using hf
    simpa [b, he, hf] using ih v (v :: used) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computed :
    ((go 9 1 [1,0]).filter (fun l => kept (0 :: 1 :: l))) =
       [[2,3,4,5,6,7,8,9,10]] := by
  decide

/-- Every Hamiltonian cyclic listing can be rotated and oriented so that
it begins 0,1 when it contains the fixed marked edge {0,1}. This exact
normalized statement verifies all such listings. -/
theorem unique_normalized (l : List Nat) (hlen : l.length = 9)
    (h : eligible 1 [1,0] l) (hmarks : kept (0 :: 1 :: l) = true) :
    0 :: 1 :: l = red := by
  have hm : l ∈ go 9 1 [1,0] := by simpa [hlen] using complete l 1 [1,0] h
  have H : l ∈ (go 9 1 [1,0]).filter (fun l => kept (0 :: 1 :: l)) :=
    List.mem_filter.mpr ⟨hm, hmarks⟩
  rw [computed] at H
  have hl : l = [2,3,4,5,6,7,8,9,10] := List.mem_singleton.mp H
  rw [hl]; decide

def vertexListing (L : List Nat) : Prop :=
  L.Nodup ∧ L.length = 11 ∧ ∀ v ∈ L, v < 11

theorem given_cycles :
    vertexListing red ∧ vertexListing blue ∧
     (cyclePairs blue).all (fun e => !(undirected (cyclePairs red) e.1 e.2)) = true := by
  unfold vertexListing
  decide

theorem marks_are_disjoint : ([0,1,3,4,6,7,8,9] : List Nat).Nodup := by decide

#print axioms computed
#print axioms unique_normalized
#print axioms given_cycles
#print axioms marks_are_disjoint
end MarkedFour
