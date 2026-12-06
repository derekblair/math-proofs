import WordTableSpec
namespace TripodTerminal

def widthStep (dest : Nat→Nat) (a : Array UInt16) (i : Nat) : Array UInt16 :=
  let l := clearLowest i
  let q := (i-l).log2
  a.push (a[l]! ||| ((1 : UInt16) <<< (dest q).toUInt16))

def WidthExact (dest : Nat→Nat) (a : Array UInt16) (n : Nat) : Prop :=
  a.size=n ∧ ∀ i<n, a[i]! = imageOf dest i

theorem width_initial (d : Nat→Nat) : WidthExact d #[0] 1 := by
  constructor
  · rfl
  · intro i h
    have hi : i=0 := by omega
    subst i
    have H (xs : List Nat) (a : UInt16) :
      xs.foldl (fun z j => if (0:Nat).testBit j then
        z ||| ((1 : UInt16) <<< (d j).toUInt16) else z) a = a := by
      induction xs with
      | nil => rfl
      | cons j xs ih => rw [List.foldl_cons]; simpa only [Nat.zero_testBit, Bool.false_eq_true, if_false] using ih
    exact (H (List.range 16) 0).symm

theorem width_step_exact (d : Nat→Nat) (a : Array UInt16) (n : Nat)
    (hn : 0<n) (hn16 : n<65536) (hd : ∀ j<16,d j<16)
    (ha : WidthExact d a n) : WidthExact d (widthStep d a n) (n+1) := by
  constructor
  · simp [widthStep,ha.1]
  · intro i hi
    have hbound : i < (widthStep d a n).size := by simpa [widthStep,ha.1] using hi
    rw [getElem!_pos (widthStep d a n) i hbound]
    simp only [widthStep,Array.getElem_push]
    by_cases h : i<n
    · have h' : i<a.size := ha.1.symm ▸ h
      rw [dif_pos h']
      simpa [getElem!_pos a i h'] using ha.2 i h
    · have h' : ¬i<a.size := by rwa [ha.1]
      have e : i=n := by omega
      rw [dif_neg h',e]
      have hl : clearLowest n < n := (clearLowest_actual n hn).1
      rw [ha.2 _ hl]
      exact (imageOf_step d n hn hn16 hd).symm

theorem width_range_exact (d : Nat→Nat) (a : Array UInt16) (start count : Nat)
    (hs : 0<start) (hBound : start+count≤65536)
    (hd : ∀ j<16,d j<16) (ha : WidthExact d a start) :
    WidthExact d ((List.range' start count).foldl (widthStep d) a) (start+count) := by
  induction count generalizing a start with
  | zero => simpa
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons]
    have ht := width_step_exact d a start hs (by omega) hd ha
    rw [show start + (n+1) = start+1+n by omega]
    exact ih (widthStep d a start) (start+1) (by omega) (by omega) ht

#print axioms width_range_exact
end TripodTerminal
