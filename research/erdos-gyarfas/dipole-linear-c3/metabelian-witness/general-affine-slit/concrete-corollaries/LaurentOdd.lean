import LaurentFinal

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F]

def powAdd (U : F →+ F) : ℕ → (F →+ F)
  | 0 => AddMonoidHom.id F
  | n+1 => U.comp (powAdd U n)

private theorem pow_add (U : F →+ F) (m n : ℕ) (x : F) :
    powAdd U (m+n) x=powAdd U m (powAdd U n x) := by
  induction m with
  | zero => simp [powAdd]
  | succ m ih => simp only [Nat.succ_add,powAdd,AddMonoidHom.comp_apply,ih]

private theorem pow_comm (U : F →+ F) (n : ℕ) (x : F) :
    powAdd U n (U x)=U (powAdd U n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powAdd,AddMonoidHom.comp_apply,ih]

private theorem odd_cannot_negate (U : F →+ F) (k : ℕ)
    (period : ∀ x, powAdd U (2*k+1) x=x)
    (half : Function.Injective (fun x : F => x+x)) {z : F} (hz : U z= -z) : z=0 := by
  have two : U (U z)=z := hz ▸ (by rw [map_neg,hz,neg_neg] : U (-z)=z)
  have ep (j : ℕ) : powAdd U (2*j) z=z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ]
      change U (U (powAdd U (2*j) z))=z
      rw [ih,two]
  have zz : z= -z := by
    calc
      _ = powAdd U (2*k+1) z := (period z).symm
      _ = U z := by change U (powAdd U (2*k) z)=U z; rw [ep]
      _ = _ := hz
  apply half
  change z+z=0+0
  exact (congrArg (z+·) zz).trans (by simp)

private def normAdd (U : F →+ F) : ℕ → (F →+ F)
  | 0 => 0
  | k+1 => AddMonoidHom.id F + (normAdd U k).comp U

private theorem norm_telescopes (U : F →+ F) (n : ℕ) (x : F) :
    normAdd U n (U x)-normAdd U n x=powAdd U n x-x := by
  induction n generalizing x with
  | zero => simp [normAdd,powAdd]
  | succ n ih =>
    change U x + normAdd U n (U (U x)) - (x+normAdd U n (U x)) = U (powAdd U n x)-x
    calc
      _ = U x-x+(normAdd U n (U (U x))-normAdd U n (U x)) := by abel
      _ = _ := by rw [ih (U x),pow_comm]; abel

private theorem quotient_norm (T : F ≃+ F) (n : ℕ) (x : F) :
    qdiff T (normAdd T.toAddMonoidHom n x)=n • qdiff T x := by
  induction n generalizing x with
  | zero => simp [normAdd]
  | succ n ih =>
    change qdiff T (x+normAdd T.toAddMonoidHom n (T x))=(n+1) • qdiff T x
    rw [map_add,ih,invariant_qdiff,succ_nsmul]
    abel

theorem odd_period_quotient_no_two (T : F ≃+ F) (k : ℕ)
    (period : ∀ x, powAdd T.toAddMonoidHom (2*k+1) x=x)
    (half : Function.Injective (fun x : F => x+x)) :
    Function.Injective (fun x : F ⧸ (differenceHom T).range => x+x) := by
  let J := (differenceHom T).range
  let P := qdiff T
  let N := normAdd T.toAddMonoidHom (2*k+1)
  have kill (x : F) (hx : x∈J) : N x=0 := by
    obtain ⟨y,hy⟩ := hx
    change T y-y=x at hy
    rw [← hy,map_sub]
    exact (norm_telescopes T.toAddMonoidHom (2*k+1) y).trans
      (sub_eq_zero.mpr (period y))
  intro x y h
  have rep (z : F ⧸ J) : ∃ v, P v=z := QuotientAddGroup.mk_surjective z
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  change P a+P a=P b+P b at h
  let d := a-b
  have h0 : P d+P d=0 := by
    simp only [d,map_sub]
    rw [show P a-P b+(P a-P b)=(P a+P a)-(P b+P b) by abel,h,sub_self]
  have hd2 : d+d∈J := (QuotientAddGroup.eq_zero_iff _).mp (by simpa only [map_add] using h0)
  have nn : N d+N d=0 := by simpa only [map_add] using kill _ hd2
  have nz : N d=0 := half (by simpa using nn)
  have qn : (2*k+1) • P d=0 := (quotient_norm T (2*k+1) d).symm.trans (by rw [show qdiff T (N d) = qdiff T (0:F) from congrArg (qdiff T) nz,map_zero])
  have qq : P d=0 := by
    rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,h0,nsmul_zero,zero_add] at qn
    exact qn
  exact sub_eq_zero.mp (by simpa only [d,map_sub] using qq)

theorem affine_slit_dyadic_of_odd_period (T : F ≃+ F) (a b : F) (k : ℕ)
    (period : ∀ x, powAdd T.toAddMonoidHom (2*k+1) x=x)
    (half : Function.Injective (fun x : F => x+x))
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  have anti : antiFree T := by
    intro x y h
    have h' : T (x-y)+(x-y)=0 := by
      calc
        _ = (T x+x)-(T y+y) := by simp only [map_sub]; abel
        _ = 0 := sub_eq_zero.mpr h
    have hd : T (x-y)= -(x-y) := eq_neg_of_add_eq_zero_left h'
    exact sub_eq_zero.mp (odd_cannot_negate T.toAddMonoidHom k period half hd)
  have hplus : T (T (b-a)) ≠ -(b-a) := by
    let U := T.toAddMonoidHom.comp T.toAddMonoidHom
    have ip (n : ℕ) (x : F) : powAdd U n x=powAdd T.toAddMonoidHom (2*n) x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.mul_succ]
        change T (T (powAdd U n x))=T (T (powAdd T.toAddMonoidHom (2*n) x))
        rw [ih]
    have UP (x : F) : powAdd U (2*k+1) x=x := by
      rw [ip,two_mul,pow_add,period,period]
    intro e
    have hd : b-a=0 := odd_cannot_negate U k UP half e
    exact hmove (by rw [hd,map_zero])
  exact affine_slit_dyadic T a b anti pa pb hmove hplus half (odd_period_quotient_no_two T k period half)


theorem pow_add_iterate (U : F →+ F) (n : ℕ) (x : F) :
    powAdd U n x = (U : F → F)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powAdd,AddMonoidHom.comp_apply,Function.iterate_succ_apply',ih]

theorem affine_slit_dyadic_of_odd_iterate (T : F ≃+ F) (a b : F) (k : ℕ)
    (period : ∀ x, (T : F → F)^[2*k+1] x=x)
    (half : Function.Injective (fun x : F => x+x))
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  apply affine_slit_dyadic_of_odd_period T a b k _ half pa pb hmove
  intro x
  simpa only [pow_add_iterate] using period x

#print axioms odd_period_quotient_no_two
#print axioms affine_slit_dyadic_of_odd_period
#print axioms affine_slit_dyadic_of_odd_iterate
end OrderTwoSlit.General
