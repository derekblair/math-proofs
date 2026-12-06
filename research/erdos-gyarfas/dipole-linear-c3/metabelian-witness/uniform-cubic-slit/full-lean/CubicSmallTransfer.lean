import CubicSmallLift
import Mathlib.Algebra.Ring.Fin

open OrderTwoRecover
namespace OrderTwoSlit.SmallCubicModels
variable {F : Type*} [AddCommGroup F]

theorem commute2 (T : F ≃+ F) (a j : F) (Ta : T a = a+j) (Tj : T j = j)
    (h3a : a+a+a=0) (h3j : j+j+j=0) (s t : Fin 3) (x : M2) :
    coord2 a j (forward2 (s,t) x) = T (coord2 a j x) + (bit3 a s + bit3 j t) := by
  change bit3 a (x.1+s) + bit3 j (x.2+x.1+t) =
    T (bit3 a x.1 + bit3 j x.2) + (bit3 a s + bit3 j t)
  simp only [bit3_add a h3a,bit3_add j h3j,map_add,bit3_map,Ta,Tj,bit3_add_point]
  abel

theorem commute3 (T : F ≃+ F) (a b j : F) (s : Fin 3)
    (Ta : T a = a+bit3 j s) (Tb : T b = b+bit3 j (s+1)) (Tj : T j = j)
    (h3a : a+a+a=0) (h3b : b+b+b=0) (h3j : j+j+j=0)
    (u v w : Fin 3) (x : M3) :
    coord3 a b j (forward3 s (u,v,w) x) =
      T (coord3 a b j x) + (bit3 a u + bit3 b v + bit3 j w) := by
  change bit3 a (x.1+u) + bit3 b (x.2.1+v) + bit3 j (x.2.2+s*x.1+(s+1)*x.2.1+w) =
    T (bit3 a x.1 + bit3 b x.2.1 + bit3 j x.2.2) + (bit3 a u + bit3 b v + bit3 j w)
  have hm : bit3 j ((s+1)*x.2.1) =
      bit3 j (s*x.2.1) + bit3 j (1*x.2.1) := by
    rw [← bit3_add j h3j]
    have hdistrib : ∀ p q : Fin 3, (p+1)*q = p*q + 1*q := by decide
    exact congrArg (bit3 j) (hdistrib s x.2.1)
  simp only [bit3_add a h3a,bit3_add b h3b,bit3_add j h3j,map_add,bit3_map,Ta,Tb,Tj,bit3_add_point,bit3_mul]
  rw [hm]
  abel


theorem line_lift (T : F ≃+ F) (a b j : F) (d : Fin 3)
    (Ta : T a = a+j) (Tj : T j = j)
    (h3a : a+a+a=0) (h3j : j+j+j=0)
    (hb : b = -a + bit3 j d)
    (hi : Function.Injective (coord2 a j)) :
    HasCycle (affine T a) (affine T b) 8 := by
  fin_cases d
  · change b = -a + bit3 j 0 at hb
    apply lift_from_models T line0a line0b a b (coord2 a j) hi ?_ ?_ line0Cycle
    · intro x
      simpa only [line0a,bit3_one,bit3_zero,add_zero] using commute2 T a j Ta Tj h3a h3j 1 0 x
    · intro x
      simpa only [line0b,bit3_two,← hb] using commute2 T a j Ta Tj h3a h3j 2 0 x
  · change b = -a + bit3 j 1 at hb
    apply lift_from_models T line1a line1b a b (coord2 a j) hi ?_ ?_ line1Cycle
    · intro x
      simpa only [line1a,bit3_one,bit3_zero,add_zero] using commute2 T a j Ta Tj h3a h3j 1 0 x
    · intro x
      simpa only [line1b,bit3_two,← hb] using commute2 T a j Ta Tj h3a h3j 2 1 x
  · change b = -a + -j at hb
    apply lift_from_models T line2a line2b a b (coord2 a j) hi ?_ ?_ line2Cycle
    · intro x
      simpa only [line2a,bit3_one,bit3_zero,add_zero] using commute2 T a j Ta Tj h3a h3j 1 0 x
    · intro x
      simpa only [line2b,bit3_two,← hb] using commute2 T a j Ta Tj h3a h3j 2 2 x

theorem plane_lift (T : F ≃+ F) (a b j : F) (s : Fin 3)
    (Ta : T a = a+bit3 j s) (Tb : T b = b+bit3 j (s+1)) (Tj : T j = j)
    (h3a : a+a+a=0) (h3b : b+b+b=0) (h3j : j+j+j=0)
    (hi : Function.Injective (coord3 a b j)) :
    HasCycle (affine T a) (affine T b) 32 := by
  fin_cases s
  · change T a = a+bit3 j 0 at Ta
    change T b = b+bit3 j (0+1) at Tb
    apply lift_from_models T plane0a plane0b a b (coord3 a b j) hi ?_ ?_ plane0Cycle
    · intro x
      simpa only [plane0a,bit3_one,bit3_zero,add_zero] using commute3 T a b j 0 Ta Tb Tj h3a h3b h3j 1 0 0 x
    · intro x
      simpa only [plane0b,bit3_one,bit3_zero,add_zero,zero_add] using commute3 T a b j 0 Ta Tb Tj h3a h3b h3j 0 1 0 x
  · change T a = a+bit3 j 1 at Ta
    change T b = b+bit3 j (1+1) at Tb
    apply lift_from_models T plane1a plane1b a b (coord3 a b j) hi ?_ ?_ plane1Cycle
    · intro x
      simpa only [plane1a,bit3_one,bit3_zero,add_zero] using commute3 T a b j 1 Ta Tb Tj h3a h3b h3j 1 0 0 x
    · intro x
      simpa only [plane1b,bit3_one,bit3_zero,add_zero,zero_add] using commute3 T a b j 1 Ta Tb Tj h3a h3b h3j 0 1 0 x
  · change T a = a+bit3 j 2 at Ta
    change T b = b+bit3 j (2+1) at Tb
    apply lift_from_models T plane2a plane2b a b (coord3 a b j) hi ?_ ?_ plane2Cycle
    · intro x
      simpa only [plane2a,bit3_one,bit3_zero,add_zero] using commute3 T a b j 2 Ta Tb Tj h3a h3b h3j 1 0 0 x
    · intro x
      simpa only [plane2b,bit3_one,bit3_zero,add_zero,zero_add] using commute3 T a b j 2 Ta Tb Tj h3a h3b h3j 0 1 0 x

#print axioms line_lift
#print axioms plane_lift
end OrderTwoSlit.SmallCubicModels
