import Std

theorem threshold_tie (x : Int) : 0 ≤ x ↔ 0 < 2*x+1 := by omega

def signBits (s : Nat → Int) (r : Nat) : List Bool :=
  (List.range r).map (fun j => decide (0 ≤ s j))

def shiftedSignBits (s : Nat → Int) (r : Nat) : List Bool :=
  (List.range r).map (fun j => decide (0 < 2 * s j + 1))

theorem signBits_tieExact (s : Nat → Int) (r : Nat) :
    signBits s r = shiftedSignBits s r := by
  unfold signBits shiftedSignBits
  apply List.map_congr_left
  intro j hj
  simp [threshold_tie]

def jointCount (xs : List α) (scores : α → Nat → Int) (r : Nat)
    (post : List Bool → Bool) : Nat :=
  (xs.filter (fun x => post (signBits (scores x) r))).length

theorem jointCount_tieExact (xs : List α) (scores : α → Nat → Int)
    (r : Nat) (post : List Bool → Bool) :
    jointCount xs scores r post =
    (xs.filter (fun x => post (shiftedSignBits (scores x) r))).length := by
  unfold jointCount
  simp only [signBits_tieExact]

#print axioms jointCount_tieExact
