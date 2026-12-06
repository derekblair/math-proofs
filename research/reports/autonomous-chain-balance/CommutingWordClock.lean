import Std.Tactic
namespace CommutingWordClock

def step (s t a b : Int) : Int × Int :=
  (s*a+t*b, t*a+(s+t)*b)

theorem commutingLetterModes (s t u v a b : Int) :
    step s t (step u v a b).1 (step u v a b).2 =
    step u v (step s t a b).1 (step s t a b).2 := by
  simp only [step, Prod.mk.injEq]
  constructor <;> grind

theorem bilinearTrace (v w x y a b c d : Int) :
    (v+x)*(a*w+b*y)+(v-x)*(c*w+d*y) =
      (a+c)*v*w + (b+d)*v*y + (a-c)*x*w + (b-d)*x*y := by grind

def clockStep (left right : Int) := right - left

theorem cutClockDrop (pref suff weight : Int) :
    clockStep (pref+weight) (suff-weight) = clockStep pref suff-2*weight := by
  simp only [clockStep]; omega

theorem anchorBounds (pref suff weight : Int)
    (h0 : clockStep pref suff >= 0)
    (h1 : clockStep (pref+weight) (suff-weight) < 0) :
    0 <= clockStep pref suff ∧ clockStep pref suff < 2*weight := by
  rw [cutClockDrop] at h1
  omega

theorem leadingTie (b c u v d : Int) (h : b*u+c*v=0) :
  b*u+c*v+d*u*v = d*u*v := by rw [h, Int.zero_add]

#print axioms commutingLetterModes
#print axioms bilinearTrace
#print axioms cutClockDrop
#print axioms anchorBounds
#print axioms leadingTie
end CommutingWordClock
