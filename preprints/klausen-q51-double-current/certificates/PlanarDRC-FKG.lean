import Mathlib
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace BrianPlanarDRCFKG
-- Triangular bipyramid K5 minus edge 0--4, uniform tanh J=1/2.
def edges : List (Nat × Nat) := [(1, 3), (1, 2), (0, 3), (3, 4), (0, 2), (0, 1), (2, 4), (1, 4), (2, 3)]
def has (m j : Nat) : Bool := (m / 2^j) % 2 == 1
def subset (a b : Nat) : Bool := Nat.land a b == a
def parity (m : Nat) : Nat :=
  (List.range 9).foldl (fun p j =>
    if has m j then
      let e := edges[j]!
      Nat.xor p (2^e.1+2^e.2)
    else p) 0
def evenMasks : List Nat := [0, 23, 37, 50, 75, 92, 110, 121, 137, 158, 172, 187, 194, 213, 231, 240, 259, 276, 294, 305, 328, 351, 365, 378, 394, 413, 431, 440, 449, 470, 484, 499]
theorem even_masks :
    (List.range 512).filter (fun m => parity m == 0) = evenMasks := by decide
def cycleMasks : List Nat := [37, 75, 110, 137, 172, 194, 259, 294, 328, 394, 449, 484]
def nonemptyAvoid : List Nat := evenMasks.filter (fun m => m != 0 && !has m 4)
-- The twelve inclusion-minimal nonempty even subgraphs avoiding edge 4.
theorem cycle_masks :
    nonemptyAvoid.filter (fun m =>
      !(nonemptyAvoid.any (fun g => g != m && subset g m))) = cycleMasks := by decide
def eventA (m : Nat) : Bool := has m 4
def eventB (m : Nat) : Bool := nonemptyAvoid.any (fun g => subset g m)
theorem cycle_indicator :
    (List.range 512).all (fun m =>
      eventB m == cycleMasks.any (fun g => subset g m)) = true := by decide

-- Both events are increasing in the ordinary subset order.
def maskSet (m : Nat) : Finset Nat := (Finset.range 9).filter (fun j => has m j)
def Aset (S : Finset Nat) : Prop := 4 ∈ S
def Bset (S : Finset Nat) : Prop :=
  ∃ g ∈ nonemptyAvoid, maskSet g ⊆ S
theorem A_increasing : Monotone Aset := by
  intro S U h hA
  exact h hA
theorem B_increasing : Monotone Bset := by
  intro S U h hB
  rcases hB with ⟨g,hg,hsub⟩
  exact ⟨g,hg,fun j hj => h (hsub hj)⟩

def prod (f : Nat → Nat) : Nat := (List.range 9).foldl (fun p j => p*f j) 1
def loopWeight (m : Nat) : Nat := prod (fun j => if has m j then 1 else 2)
-- Two independent even subgraphs, weights (1/2)^|m|, and independent
-- Bernoulli(1/4) on each edge. Probability for all edges of d absent:
-- both even subgraphs avoid d and every sprinkle in d is closed.
-- Common integer normalization for the two loop weights and sprinkle.
def closedWeight (d : Nat) : Nat :=
  let z := (evenMasks.filter (fun m => Nat.land m d == 0)).foldl
    (fun s m => s+loopWeight m) 0
  z^2 * prod (fun j => if has d j then 3 else 4)

def aCoeff : List (Nat × Int) := [(0, 1), (16, -1)]
def bCoeff : List (Nat × Int) := [(0, 1), (15, -1), (43, -1), (47, 1), (71, -1), (75, -1), (77, -1), (78, -1), (79, 4), (99, -1), (103, 1), (105, -1), (106, -1), (107, 4), (109, 1), (110, 1), (111, -4), (139, -1), (141, -1), (142, -1), (143, 3), (169, -1), (170, -1), (171, 3), (173, 1), (174, 1), (175, -3), (195, -1), (197, -1), (198, -1), (199, 3), (203, 2), (205, 2), (206, 2), (207, -6), (225, -1), (226, -1), (227, 3), (229, 1), (230, 1), (231, -3), (233, 2), (234, 2), (235, -6), (237, -2), (238, -2), (239, 6), (263, -1), (267, -1), (270, -1), (271, 3), (291, -1), (295, 1), (298, -1), (299, 3), (302, 1), (303, -3), (325, -1), (327, 2), (329, -1), (331, 2), (332, -1), (333, 3), (334, 2), (335, -6), (353, -1), (355, 2), (357, 1), (359, -2), (360, -1), (361, 3), (362, 2), (363, -6), (364, 1), (365, -3), (366, -2), (367, 6), (387, -1), (389, -1), (390, -1), (391, 3), (393, -1), (395, 3), (396, -1), (397, 3), (398, 3), (399, -7), (417, -1), (418, -1), (419, 3), (421, 1), (422, 1), (423, -3), (424, -1), (425, 3), (426, 3), (427, -7), (428, 1), (429, -3), (430, -3), (431, 7), (449, -1), (451, 2), (452, -1), (453, 4), (454, 2), (455, -6), (457, 2), (459, -4), (460, 2), (461, -6), (462, -4), (463, 10), (480, -1), (481, 4), (482, 2), (483, -6), (484, 1), (485, -4), (486, -2), (487, 6), (488, 2), (489, -6), (490, -4), (491, 10), (492, -2), (493, 6), (494, 4), (495, -10)]
def value (cs : List (Nat × Int)) (closed : Nat) : Int :=
  cs.foldl (fun s p => s + if subset p.1 closed then p.2 else 0) 0
theorem a_indicator :
    (List.range 512).all (fun d =>
      value aCoeff d == if eventA (511-d) then 1 else 0) = true := by decide
theorem b_indicator :
    (List.range 512).all (fun d =>
      value bCoeff d == if eventB (511-d) then 1 else 0) = true := by decide
def total : Int := closedWeight 0
def aWeight : Int := aCoeff.foldl (fun s p => s+p.2*(closedWeight p.1 : Int)) 0
def bWeight : Int := bCoeff.foldl (fun s p => s+p.2*(closedWeight p.1 : Int)) 0
def abWeight : Int := aCoeff.foldl (fun s p =>
    s+bCoeff.foldl (fun u q =>
      u+p.2*q.2*(closedWeight (Nat.lor p.1 q.1) : Int)) 0) 0
theorem exact_totals :
    total = 516742447104 ∧ aWeight = 302452310016 ∧
    bWeight = 402547802112 ∧ abWeight = 235523801088 := by decide
theorem strict_negative_association :
    abWeight * total < aWeight * bWeight := by
  rcases exact_totals with ⟨hT,hA,hB,hAB⟩
  rw [hT,hA,hB,hAB]
  norm_num
theorem reduced_gap : 7122*9479 > 5546*12168 := by decide

#print axioms even_masks
#print axioms cycle_masks
#print axioms cycle_indicator
#print axioms A_increasing
#print axioms B_increasing
#print axioms a_indicator
#print axioms b_indicator
#print axioms exact_totals
#print axioms strict_negative_association
#print axioms reduced_gap
end BrianPlanarDRCFKG
