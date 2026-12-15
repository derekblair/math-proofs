import CubicDifference
import CubicSmallModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic

open OrderTwoRecover
namespace OrderTwoSlit.SmallCubicModels
variable {F : Type*} [AddCommGroup F]

def bit3 (a : F) (i : Fin 3) : F :=
  if i = 0 then 0 else if i = 1 then a else -a

@[simp] theorem bit3_zero (a : F) : bit3 a 0 = 0 := rfl
@[simp] theorem bit3_one (a : F) : bit3 a 1 = a := rfl
@[simp] theorem bit3_two (a : F) : bit3 a 2 = -a := rfl

theorem bit3_map (T : F ≃+ F) (a : F) (i : Fin 3) :
    T (bit3 a i) = bit3 (T a) i := by
  fin_cases i <;> simp [bit3]

theorem bit3_add (a : F) (h : a+a+a=0) (i k : Fin 3) :
    bit3 a (i+k) = bit3 a i + bit3 a k := by
  have h' : a+a = -a := eq_neg_of_add_eq_zero_left h
  have h'' : -a+-a = a := by rw [← neg_add, h', neg_neg]
  fin_cases i <;> fin_cases k <;> simp [bit3, h', h'']

theorem bit3_neg (a : F) (i : Fin 3) :
    bit3 (-a) i = -bit3 a i := by fin_cases i <;> simp [bit3]

theorem bit3_add_point (a b : F) (i : Fin 3) :
    bit3 (a+b) i = bit3 a i + bit3 b i := by fin_cases i <;> simp [bit3, add_comm]

theorem bit3_mul (a : F) (s i : Fin 3) :
    bit3 (bit3 a s) i = bit3 a (s*i) := by
  fin_cases s <;> fin_cases i <;> simp [bit3]

theorem bit3_injective (a : F) (h : a ≠ 0)
    (hd : Function.Injective (fun z : F => z+z)) :
    Function.Injective (bit3 a) := by
  have hn : a ≠ -a := by
    intro e
    apply h
    apply hd
    change a+a = 0+0
    calc
      _ = -a+a := congrArg (· + a) e
      _ = _ := by simp
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp_all [bit3]

theorem shift_diff_add (T : F ≃+ F) (x y : F) :
    difference T (x+y) = difference T x + difference T y := by
  simp only [difference,map_add]; abel

theorem shift_diff_neg (T : F ≃+ F) (x : F) :
    difference T (-x) = -difference T x := by
  simp only [difference,map_neg]; abel

theorem cubic_image_three_basic (T : F ≃+ F) (j x : F)
    (hx : difference T x = j) (hj : j ≠ 0)
    (hd : Function.Injective (fun z : F => z+z))
    (hc : ∀ z, cub T z = z)
    (hJ : ∀ z, difference T z = 0 ∨ difference T z = j ∨ difference T z = -j) :
    T j = j ∧ j+j+j = 0 := by
  have tm : difference T (T x) = T j := by
    rw [← hx]; simp [difference,map_sub]
  have tj : T j ≠ 0 := by
    intro z
    exact hj (T.injective (z.trans (map_zero T).symm))
  have hfix : T j = j := by
    rcases hJ (T x) with h0|h1|h2
    · exact False.elim (tj (tm.symm.trans h0))
    · exact tm.symm.trans h1
    · have e : T j = -j := tm.symm.trans h2
      have es : T (T j) = j := by rw [e,map_neg,e,neg_neg]
      have et : T (T (T j)) = -j := by rw [es,e]
      have hcj : T (T (T j)) = j := hc j
      have en : j = -j := hcj.symm.trans et
      exfalso
      apply hj
      apply hd
      calc
        j+j = -j+j := congrArg (· + j) en
        _ = 0+0 := by simp
  have hs : difference T (x+x) = j+j := by rw [shift_diff_add,hx]
  refine ⟨hfix, ?_⟩
  rcases hJ (x+x) with h0|h1|h2
  · exact False.elim (hj (hd ((hs.symm.trans h0).trans (zero_add 0).symm)))
  · have he : j+j = j := hs.symm.trans h1
    exact False.elim (hj ((add_left_cancel (he.trans (add_zero j).symm))))
  · calc
      j+j+j = -j+j := congrArg (· + j) (hs.symm.trans h2)
      _ = 0 := neg_add_cancel j

theorem t_cubic_norm_of_small (T : F ≃+ F) {j z : F}
    (hTJ : T j = j)
    (hj3 : j+j+j=0)
    (hNz : difference T z = 0 ∨ difference T z = j ∨ difference T z = -j) :
    z + T z + T (T z) = z + z + z := by
  have hz : T z = z + difference T z := by simp [difference] <;> abel
  have hf : T (difference T z) = difference T z := by
    rcases hNz with h|h|h <;> rw [h] <;> simp [hTJ]
  have hn : difference T z + difference T z + difference T z = 0 := by
    rcases hNz with h|h|h <;> rw [h]
    · simp
    · exact hj3
    · rw [← neg_add,← neg_add,hj3,neg_zero]
  calc
    _ = (z+z+z) + (difference T z + difference T z + difference T z) := by
      rw [congrArg T hz,map_add,hf,hz]; abel
    _ = _ := by rw [hn,add_zero]

#print axioms cubic_image_three_basic
#print axioms t_cubic_norm_of_small
end OrderTwoSlit.SmallCubicModels
