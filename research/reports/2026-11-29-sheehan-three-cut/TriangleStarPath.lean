import Std.Tactic
namespace TriangleStarPath

abbrev Edge := Nat × Nat

def gadget : List (List Nat) :=
  [[0,4,13],[1,6,14],[2,5,12],[3,8,10],[7,9,11]]

def choices : List (List Nat) → List (List Edge)
  | [] => [[]]
  | t :: ts =>
      let opts := [(t[0]!,t[1]!),(t[1]!,t[2]!),(t[2]!,t[0]!)]
      opts.flatMap (fun e => (choices ts).map (e :: ·))

def touched (E : List Edge) (v : Nat) : Bool :=
  E.any (fun e => e.1 == v || e.2 == v)

def omissions (E : List Edge) : List Nat → Bool → Option (List Nat)
  | [], prev => if prev then none else some []
  | v :: vs, prev =>
      let t := touched E v
      if prev && !t then none else
        let next := t && !prev
        match omissions E vs next with
        | none => none
        | some r => some (if next then v :: r else r)

def redEdges (R : List Nat) : List Edge :=
  ((List.range 14).filter (fun i => !(R.contains i))).map (fun i => (i,i+1))

def grow (E : List Edge) (m : Nat) : Nat :=
  E.foldl (fun s e =>
    let s := if m.testBit e.1 then s ||| (1 <<< e.2) else s
    if m.testBit e.2 then s ||| (1 <<< e.1) else s) m

def connected (E : List Edge) : Bool :=
  (List.range 15).foldl (fun m _ => grow E m) 1 == (1 <<< 15) - 1

def feasible (E : List Edge) : Bool :=
  (omissions E (List.range 15) false).isSome

def good (E : List Edge) : Bool :=
  match omissions E (List.range 15) false with
  | none => false
  | some R => connected (E ++ redEdges R)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_choices_checked :
    (choices gadget).length = 243 ∧
    ((choices gadget).filter feasible).length = 30 ∧
    (choices gadget).all (fun E => !(good E)) = true := by decide

-- Local four-terminal pairing equation: exactly two of the three
-- closure pairings are connected when the outside is two paths.
def oneCircuit (outer inner : Fin 3) : Bool := outer != inner
theorem pairing_relation (outer : Fin 3) :
    (oneCircuit outer 0 ^^ oneCircuit outer 1) = oneCircuit outer 2 := by
  cases outer with
  | mk v h =>
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv with h0 | h1 | h2 <;> subst v <;> decide +revert

def omissionBits : List Nat → List Bool → List Nat
  | v :: vs, b :: bs => if b then v :: omissionBits vs bs else omissionBits vs bs
  | _, _ => []

def degreeOK (E : List Edge) : List Nat → List Bool → Bool → Bool
  | [], [], prev => !prev
  | v :: vs, b :: bs, prev =>
      (prev.toNat + b.toNat == (touched E v).toNat) && degreeOK E vs bs b
  | _, _, _ => false

theorem omissions_complete (E : List Edge) (vs : List Nat) (bs : List Bool) (prev : Bool)
   (h : degreeOK E vs bs prev = true) :
   omissions E vs prev = some (omissionBits vs bs) := by
  induction vs generalizing bs prev with
  | nil =>
    cases bs <;> cases prev <;> simp_all [degreeOK, omissions, omissionBits]
  | cons v vs ih =>
    cases bs with
    | nil => simp [degreeOK] at h
    | cons b bs =>
      cases prev <;> cases b <;> cases ht : touched E v <;>
       simp [degreeOK, ht, Bool.toNat, omissions, omissionBits] at h ⊢
      all_goals first | contradiction | exact ih _ _ h | rw [ih _ _ h]

theorem no_saturating_omission (E : List Edge) (bs : List Bool)
    (he : E ∈ choices gadget) (hb : degreeOK E (List.range 15) bs false = true) :
    connected (E ++ redEdges (omissionBits (List.range 15) bs)) = false := by
  have hall := (all_choices_checked).2.2
  have hgood : !(good E) = true := (List.all_eq_true.mp hall) E he
  have hscan := omissions_complete E (List.range 15) bs false hb
  simp [good, hscan] at hgood
  exact hgood

#print axioms omissions_complete
#print axioms no_saturating_omission

def adjacent (E : List Edge) (a b : Nat) : Bool :=
  E.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

def validTail (E : List Edge) : Nat → List Nat → List Nat → Bool
  | a, rem, [] => rem.isEmpty && (a == 14)
  | a, rem, b :: bs =>
      (rem.contains b && adjacent E a b) && validTail E b (rem.erase b) bs

def paths (E : List Edge) : Nat → Nat → List Nat → List (List Nat)
  | 0, a, rem => if rem.isEmpty && (a == 14) then [[]] else []
  | k+1, a, rem =>
      rem.flatMap (fun b => if adjacent E a b then
        (paths E k b (rem.erase b)).map (b :: ·) else [])

theorem validTail_mem (E : List Edge) (a : Nat) (rem w : List Nat)
    (h : validTail E a rem w = true) :
    w ∈ paths E w.length a rem := by
  induction w generalizing a rem with
  | nil =>
    simp [validTail] at h
    simp [paths, h]
  | cons b bs ih =>
    simp only [validTail, Bool.and_eq_true] at h
    obtain ⟨⟨hmem, hadj⟩, htail⟩ := h
    have hrest := ih b (rem.erase b) htail
    simp only [List.length_cons, paths, List.mem_flatMap]
    refine ⟨b, List.contains_iff_mem.mp hmem, ?_⟩
    simp [hadj, List.mem_map, hrest]

def hasPath (E : List Edge) : Bool :=
  match omissions E (List.range 15) false with
  | none => false
  | some R => !(paths (E ++ redEdges R) 14 0 (List.range' 1 14)).isEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_literal_paths_absent :
    (choices gadget).all (fun E => !(hasPath E)) = true := by decide

theorem no_full_active_path (E : List Edge) (bs : List Bool) (w : List Nat)
    (he : E ∈ choices gadget)
    (hb : degreeOK E (List.range 15) bs false = true)
    (hw : w.length = 14) :
    validTail (E ++ redEdges (omissionBits (List.range 15) bs))
       0 (List.range' 1 14) w = false := by
  have hscan := omissions_complete E (List.range 15) bs false hb
  have hnone : !(hasPath E) = true := (List.all_eq_true.mp all_literal_paths_absent) E he
  simp [hasPath, hscan] at hnone
  cases hv : validTail (E ++ redEdges (omissionBits (List.range 15) bs))
      0 (List.range' 1 14) w
  · rfl
  · have hm := validTail_mem _ _ _ _ hv
    rw [hw] at hm
    simp_all

theorem partial_alternate :
    validTail ([(0,13),(1,14)] ++ redEdges [0,13]) 0
      (List.range' 1 14) [13,12,11,10,9,8,7,6,5,4,3,2,1,14] = true := by decide

#print axioms validTail_mem
#print axioms all_literal_paths_absent
#print axioms no_full_active_path
#print axioms partial_alternate

#print axioms all_choices_checked
#print axioms pairing_relation
end TriangleStarPath

namespace TouchSubsetBarrier
abbrev Edge := Nat × Nat

def red : List Edge := (List.range 12).map (fun i => (i,(i+1)%12))
def blue : List Edge := [(8,11),(11,4),(4,8),(3,0),(0,6),(6,3)]
def graph : List Edge := red ++ blue
def adjacent (E : List Edge) (a b : Nat) : Bool :=
  E.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
def cycleTail (E : List Edge) : Nat → List Nat → List Nat → Bool
  | a, rem, [] => rem.isEmpty && adjacent E a 0
  | a, rem, b :: bs =>
      (rem.contains b && adjacent E a b) && cycleTail E b (rem.erase b) bs
def cycles (E : List Edge) : Nat → Nat → List Nat → List (List Nat)
  | 0, a, rem => if rem.isEmpty && adjacent E a 0 then [[]] else []
  | k+1, a, rem =>
      rem.flatMap (fun b => if adjacent E a b then
        (cycles E k b (rem.erase b)).map (b :: ·) else [])
theorem cycleTail_mem (E : List Edge) (a : Nat) (rem w : List Nat)
    (h : cycleTail E a rem w = true) :
    w ∈ cycles E w.length a rem := by
  induction w generalizing a rem with
  | nil =>
    simp [cycleTail] at h
    simp [cycles, h]
  | cons b bs ih =>
    simp only [cycleTail, Bool.and_eq_true] at h
    obtain ⟨⟨hmem, hadj⟩, htail⟩ := h
    have hrest := ih b (rem.erase b) htail
    simp only [List.length_cons, cycles, List.mem_flatMap]
    refine ⟨b, List.contains_iff_mem.mp hmem, ?_⟩
    simp [hadj, List.mem_map, hrest]

def increasing : List Nat := List.range' 1 11
def decreasing : List Nat := increasing.reverse
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem only_two_orientations :
    cycles graph 11 0 increasing = [increasing,decreasing] := by decide

theorem no_alternate (w : List Nat) (hw : w.length = 11)
    (h : cycleTail graph 0 increasing w = true) :
    w = increasing ∨ w = decreasing := by
  have hm := cycleTail_mem _ _ _ _ h
  rw [hw, only_two_orientations] at hm
  simpa using hm

def switched : List Edge :=
  [(0,1),(1,2),(2,3),(4,5),(5,6),(12,7),(7,8),(8,9),(9,10),(10,11),
   (11,4),(6,3),(12,0)]
theorem invalid_lift_connected :
    cycleTail switched 0 (List.range' 1 12)
      [1,2,3,6,5,4,11,10,9,8,7,12] = true := by decide

#print axioms cycleTail_mem
#print axioms only_two_orientations
#print axioms no_alternate
#print axioms invalid_lift_connected
end TouchSubsetBarrier
