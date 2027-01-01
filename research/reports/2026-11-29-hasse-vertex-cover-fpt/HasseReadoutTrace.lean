import HasseDivideTrace
import HasseRecovery

/-! Normalize an integral signed fraction by division of magnitudes.
The width comes from the fraction bound, including its endpoints.
The program does not need to know the answer or the signs. -/
namespace HasseCounting.Stack.Div
open HasseCounting.Stack.Mul HasseVertexCoverFPT

inductive State
  | start | test (e a g : Bool) | back (e q : Bool)
  | sub (q a c : Bool) | rewind | done
  deriving DecidableEq, Fintype

variable {K : Type}

def controller : Program (Reg K) State
  | .start => dispatch .test .done
  | .test e a g => compareCode .test .back e a g
  | .back e q => Mul.restore (.back e q) (.sub q e q)
  | .sub q a c => subtractCode .sub .rewind q a c
  | .rewind => Mul.restore .rewind .start
  | .done => .halt

theorem linked : Linked (controller (K := K)) .start .test .back .sub .rewind .done :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩

def bits : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,n => (n % 2 == 1) :: bits w (n/2)

@[simp] theorem bits_length (w n : ℕ) : (bits w n).length = w := by
  induction w generalizing n <;> simp_all [bits]

theorem bits_value (w n : ℕ) (h : n < 2^w) : value (bits w n) = n := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at h; exact (Nat.eq_zero_of_le_zero (by omega : n ≤ 0)).symm
  | succ w ih =>
    rw [pow_succ] at h
    rw [bits,value,ih _ (by omega)]
    have e : bit (n % 2 == 1) = n % 2 := by
      rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with e|e <;> rw [e] <;> rfl
    omega

def magnitude (b : ℕ) (u : ℤ) := bits (b+2) u.natAbs

theorem magnitude_spec (b : ℕ) (u : ℤ) (h : |u| ≤ (2 : ℤ)^b) :
    value (magnitude b u) = u.natAbs ∧ 2*u.natAbs ≤ 2^(b+2) := by
  have a : u.natAbs ≤ 2^b := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have z : 0 < (2 : ℕ)^b := by positivity
  have g : 2^(b+2) = 2^b*4 := by rw [pow_add]; rfl
  exact ⟨bits_value _ _ (by omega),by omega⟩

variable [DecidableEq K] (s : Store K)

def prepared (b : ℕ) (u v : ℤ) :=
  mem (data s []) (magnitude b u).reverse (magnitude b v) (zeroes (magnitude b v)) [] []

theorem normalize (b x : ℕ) (u v : ℤ) (nz : v ≠ 0)
    (hu : |u| ≤ (2 : ℤ)^b) (hv : |v| ≤ (2 : ℤ)^b) (e : (u : ℚ)/v = x) :
    ∃ q r, Trace controller (some .start) (prepared s b u v) (some .done)
        (mem (data s q) [] (magnitude b v) r [] []) (ticks (b+2) (b+2)) ∧
      value q = x ∧ value r = 0 := by
  have prod : u = (x : ℤ)*v := by
    exact_mod_cast (div_eq_iff (show (v : ℚ) ≠ 0 by exact_mod_cast nz)).mp e
  have mul : u.natAbs = x * v.natAbs := by rw [prod,Int.natAbs_mul,Int.natAbs_natCast]
  have pos := Int.natAbs_pos.mpr nz
  obtain ⟨a,_⟩ := magnitude_spec b u hu
  obtain ⟨d,fit⟩ := magnitude_spec b v hv
  obtain ⟨q,r,t,g,f⟩ := divide_result s controller .start .test .back .sub .rewind .done
    linked (magnitude b u).reverse (magnitude b v) (by rwa [d]) (by simpa [magnitude] using
      (show 2*value (magnitude b v) ≤ 2^(b+2) by rwa [d]))
  simp only [List.reverse_reverse,a,d,mul,Nat.mul_div_cancel _ pos,Nat.mul_mod_left] at g f
  exact ⟨q,r,by simpa [prepared,magnitude] using t,g,f⟩

theorem final_division (I : Input) (k : ℕ) (h : hasCoverAtMost I k) :
    let b := reconstructionFactor k*(I.n+1)^3
    ∃ u v : ℤ, v ≠ 0 ∧ |u| ≤ (2 : ℤ)^b ∧ |v| ≤ (2 : ℤ)^b ∧
      (algorithm I).value = (u : ℚ)/v ∧
      ∃ q r, Trace controller (some .start) (prepared s b u v) (some .done)
          (mem (data s q) [] (magnitude b v) r [] []) (ticks (b+2) (b+2)) ∧
        value q = count I ∧ value r = 0 := by
  obtain ⟨e,_,⟨u,v,nz,hu,hv,g,_⟩,_⟩ := algebraic_output.2.2 I k h
  exact ⟨u,v,nz,hu,hv,g,normalize s _ _ u v nz hu hv (g.symm.trans e)⟩

end HasseCounting.Stack.Div
