import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Factorial.Basic

namespace AgrawalPoissonCaps

def analyticCases : List (ℚ × ℚ × ℚ) :=
  [(1/169,76923/1000000,776284703538394915/2^56),
   (1/144,83333/1000000,703251571921150552/2^56),
   (1/100,100000/1000000,571223995292872201/2^56),
   (1/64,125000/1000000,444939024366401192/2^56),
   (1/49,142857/1000000,385023098352960356/2^56),
   (1/36,166666/1000000,319199868643507704/2^56),
   (1/25,200000/1000000,253084791819480337/2^56),
   (1/16,250000/1000000,190146430612183756/2^56),
   (1/12,288675/1000000,157998389788168369/2^56),
   (1/9,333333/1000000,126582181306747646/2^56),
   (1/6,408248/1000000,91452489906114168/2^56),
   (1/4,500000/1000000,62770842659786716/2^56),
   (3/8,612372/1000000,39546429451761557/2^56),
   (1/2,707106/1000000,26189648279040016/2^56),
   (5/8,790569/1000000,16813438608849851/2^56),
   (3/4,866025/1000000,9806523989735040/2^56),
   (7/8,935414/1000000,4053239664633446/2^56)]

def expPoly (a : ℚ) : ℚ := ∑ k ∈ Finset.range 21, a^k/(k.factorial:ℚ)
def base (b : ℚ) : ℚ := 1/b-1
end AgrawalPoissonCaps

namespace AgrawalPoissonCaps

def thresholdS (a : ℚ) : ℕ :=
  if a = 1/169 then 30 else
  if a = 1/144 then 28 else
  if a = 1/100 then 24 else
  if a = 1/64 then 19 else
  if a = 1/49 then 17 else
  if a = 1/36 then 15 else
  if a = 1/25 then 13 else
  if a = 1/16 then 11 else
  if a = 1/12 then 9 else
  if a = 1/9 then 9 else
  if a = 1/6 then 8 else
  if a = 1/4 then 7 else
  if a = 3/8 then 7 else
  if a = 1/2 then 6 else
  if a = 5/8 then 6 else
  if a = 3/4 then 7 else
  if a = 7/8 then 12 else
  30

def perRateCost (a b S : ℚ) : ℚ :=
  3*base b/4 + (1-a)*min (1/(1+a+a^2/2)) (10/(27*a))/S +
    (1+(5/6)*S)/expPoly ((8/15)*a*S^2)

def perRateValid (t : ℚ×ℚ×ℚ) : Prop :=
  let S : ℚ := thresholdS t.1
  0 < S ∧ 1/(2*S^2) ≤ (8/15)*t.1 ∧ perRateCost t.1 t.2.1 S < t.2.2

instance (t : ℚ×ℚ×ℚ) : Decidable (perRateValid t) := by unfold perRateValid; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem perRateCases_verified : ∀ t ∈ analyticCases, perRateValid t := by
  simp only [analyticCases,List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals decide +kernel

#print axioms perRateCases_verified
end AgrawalPoissonCaps
