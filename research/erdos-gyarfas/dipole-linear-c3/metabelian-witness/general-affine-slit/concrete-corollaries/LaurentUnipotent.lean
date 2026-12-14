import LaurentOdd

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F]

private theorem pow_comm_self (N : F →+ F) (r : ℕ) (x : F) :
    powAdd N r (N x)=N (powAdd N r x) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [powAdd,AddMonoidHom.comp_apply,ih]

theorem nilpotent_cannot_negate (N U : F →+ F)
    (comm : ∀ z, U (N z)=N (U z))
    (fix : ∀ z, N z=0 → U z=z)
    (half : Function.Injective (fun x : F => x+x))
    (n : ℕ) (z : F)
    (hn : powAdd N n z=0) (h : U z= -z) : z=0 := by
  induction n generalizing z with
  | zero => exact hn
  | succ n ih =>
    have h1 : powAdd N n (N z)=0 := (pow_comm_self N n z).trans hn
    have h2 : U (N z)= -(N z) := by rw [comm,h,map_neg]
    have hz : N z=0 := ih (N z) h1 h2
    have eq : z= -z := (fix z hz).symm.trans h
    apply half
    change z+z=0+0
    exact (congrArg (z+·) eq).trans (by simp)

theorem affine_slit_dyadic_of_unipotent (T : F ≃+ F) (a b : F) (n : ℕ)
    (nil : ∀ x, ((differenceHom T : F → F)^[n]) x = 0)
    (halfF : Function.Injective (fun x : F => x+x))
    (halfQ : Function.Injective (fun x : F ⧸ (differenceHom T).range => x+x))
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 := by
  let N := differenceHom T
  have nil' (x : F) : powAdd N n x=0 := by simpa only [pow_add_iterate] using nil x
  have c (x : F) : T (N x)=N (T x) := by change T (T x-x)=T (T x)-T x; rw [map_sub]
  have f (x : F) (hx : N x=0) : T x=x := sub_eq_zero.mp hx
  have anti : antiFree T := by
    intro x y he
    have hb : T (x-y)+(x-y)=0 := by
      calc
        _ = (T x+x)-(T y+y) := by simp only [map_sub]; abel
        _ = 0 := sub_eq_zero.mpr he
    exact sub_eq_zero.mp (nilpotent_cannot_negate N T.toAddMonoidHom c f halfF n (x-y)
      (nil' _) (eq_neg_of_add_eq_zero_left hb))
  have hplus : T (T (b-a)) ≠ -(b-a) := by
    intro hh
    let U := T.toAddMonoidHom.comp T.toAddMonoidHom
    have c2 (x : F) : U (N x)=N (U x) := by
      change T (T (N x))=N (T (T x))
      rw [c,c]
    have f2 (x : F) (hx : N x=0) : U x=x := by
      change T (T x)=x
      exact (congrArg T (f x hx)).trans (f x hx)
    have hz : b-a=0 := nilpotent_cannot_negate N U c2 f2 halfF n (b-a) (nil' _) hh
    exact hmove (by rw [hz,map_zero])
  exact affine_slit_dyadic T a b anti pa pb hmove hplus halfF halfQ

theorem affine_slit_dyadic_of_unipotent_divisible (T : F ≃+ F) (a b : F) (n : ℕ)
    (nil : ∀ x, ((differenceHom T : F → F)^[n]) x = 0)
    (half : Function.Bijective (fun x : F => x+x))
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) :
    HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨
    HasCycle (affine T a) (affine T b) 16 ∨ HasCycle (affine T a) (affine T b) 32 :=
  affine_slit_dyadic_of_unipotent T a b n nil half.1 (quotient_difference_no_two T half) pa pb hmove

#print axioms affine_slit_dyadic_of_unipotent
#print axioms affine_slit_dyadic_of_unipotent_divisible
end OrderTwoSlit.General
