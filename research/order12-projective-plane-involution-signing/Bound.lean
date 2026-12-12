import Lean
namespace PP12Rooted

def sizes : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | k+1, lo, cap =>
    (List.range (cap+1)).flatMap fun s =>
      if s < lo || (k+1)*s > cap then [] else
          (sizes k s (cap-s)).map (s :: ·)

def leaves (xs : List Nat) : Bool :=
  (xs.map (fun x => x*(x-1)/2)).sum ≥ 66 &&
  (xs.filter (· != 4)).sum ≥ 12

theorem component_patterns :
  ((sizes 8 4 36 ++ sizes 9 4 36).filter leaves) =
       [[4,4,4,4,4,4,5,7],[4,4,4,4,4,4,6,6]] := by decide

theorem order12_slot_bound (a b c d e : Nat)
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7)
    (hd : d ≤ 7) (he : e ≤ 7) :
    a+b+c+d+e-5 ≤ 30 := by omega

#print axioms PP12Rooted.component_patterns
#print axioms PP12Rooted.order12_slot_bound
end PP12Rooted
