import CubicSmallStructure

open OrderTwoRecover
namespace OrderTwoSlit.SmallCubicModels
variable {F : Type*} [AddCommGroup F]

theorem bit3_sub (a : F) (h : a+a+a=0) (i k : Fin 3) :
    bit3 a (i-k) = bit3 a i - bit3 a k := by
  apply add_right_cancel (b := bit3 a k)
  rw [← bit3_add a h, sub_add_cancel, sub_add_cancel]

theorem bit3_neg_index (a : F) (h : a+a+a=0) (i : Fin 3) :
    bit3 a (-i) = -bit3 a i := by
  simpa only [zero_sub, bit3_zero] using bit3_sub a h 0 i

theorem coord2_zero (a j : F) (hj : j ≠ 0)
    (h3j : j+j+j=0)
    (hd : Function.Injective (fun z : F => z+z))
    (ha : ∀ i, a ≠ bit3 j i)
    {u w : Fin 3} (h : bit3 a u + bit3 j w = 0) : u = 0 ∧ w = 0 := by
  fin_cases u
  · change 0 + bit3 j w = 0 at h
    have h0 : bit3 j w = 0 := by simpa only [zero_add] using h
    exact ⟨rfl, bit3_injective j hj hd (h0.trans (bit3_zero j).symm)⟩
  · change a + bit3 j w = 0 at h
    exact False.elim (ha (-w) ((eq_neg_of_add_eq_zero_left h).trans (bit3_neg_index j h3j w).symm))
  · change -a + bit3 j w = 0 at h
    exact False.elim (ha w (neg_injective ((eq_neg_of_add_eq_zero_left h))))

theorem coord3_zero (a b j : F) (hj : j ≠ 0)
    (h3a : a+a+a=0) (h3j : j+j+j=0)
    (hd : Function.Injective (fun z : F => z+z))
    (ha : ∀ i, a ≠ bit3 j i)
    (hb : ∀ i w, b ≠ bit3 a i + bit3 j w)
    {u v w : Fin 3} (h : bit3 a u + bit3 b v + bit3 j w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  fin_cases v
  · change bit3 a u + 0 + bit3 j w = 0 at h
    have h0 : bit3 a u + bit3 j w = 0 := by simpa only [add_zero] using h
    exact ⟨(coord2_zero a j hj h3j hd ha h0).1,rfl,(coord2_zero a j hj h3j hd ha h0).2⟩
  · change bit3 a u + b + bit3 j w = 0 at h
    apply False.elim (hb (-u) (-w) ?_)
    rw [bit3_neg_index a h3a,bit3_neg_index j h3j]
    have ee : b + (bit3 a u + bit3 j w) = 0 := by
      simpa only [add_left_comm,add_comm,add_assoc] using h
    calc
      b = -(bit3 a u + bit3 j w) := eq_neg_of_add_eq_zero_left ee
      _ = _ := by abel
  · change bit3 a u + (-b) + bit3 j w = 0 at h
    apply False.elim (hb u w ?_)
    apply neg_injective
    have h' : -b + (bit3 a u + bit3 j w) = 0 := by
      simpa only [add_left_comm,add_comm,add_assoc] using h
    exact eq_neg_of_add_eq_zero_left h'

def coord2 (a j : F) (x : M2) := bit3 a x.1 + bit3 j x.2
def coord3 (a b j : F) (x : M3) := bit3 a x.1 + bit3 b x.2.1 + bit3 j x.2.2

theorem coord2_injective (a j : F) (hj : j ≠ 0)
    (h3a : a+a+a=0) (h3j : j+j+j=0)
    (hd : Function.Injective (fun z : F => z+z))
    (ha : ∀ i, a ≠ bit3 j i) :
    Function.Injective (coord2 a j) := by
  intro x y he
  have e : bit3 a (x.1-y.1) + bit3 j (x.2-y.2) = 0 := by
    rw [bit3_sub a h3a,bit3_sub j h3j]
    change bit3 a x.1 + bit3 j x.2 = bit3 a y.1 + bit3 j y.2 at he
    calc
      _ = (bit3 a x.1 + bit3 j x.2) - (bit3 a y.1 + bit3 j y.2) := by abel
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨hx,hy⟩ := coord2_zero a j hj h3j hd ha e
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

theorem coord3_injective (a b j : F) (hj : j ≠ 0)
    (h3a : a+a+a=0) (h3b : b+b+b=0) (h3j : j+j+j=0)
    (hd : Function.Injective (fun z : F => z+z))
    (ha : ∀ i, a ≠ bit3 j i)
    (hb : ∀ i w, b ≠ bit3 a i + bit3 j w) :
    Function.Injective (coord3 a b j) := by
  intro x y he
  have e : bit3 a (x.1-y.1) + bit3 b (x.2.1-y.2.1) + bit3 j (x.2.2-y.2.2) = 0 := by
    rw [bit3_sub a h3a,bit3_sub b h3b,bit3_sub j h3j]
    change bit3 a x.1 + bit3 b x.2.1 + bit3 j x.2.2 = bit3 a y.1 + bit3 b y.2.1 + bit3 j y.2.2 at he
    calc
      _ = (bit3 a x.1 + bit3 b x.2.1 + bit3 j x.2.2) -
        (bit3 a y.1 + bit3 b y.2.1 + bit3 j y.2.2) := by abel
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨hx,hy,hz⟩ := coord3_zero a b j hj h3a h3j hd ha hb e
  exact Prod.ext (sub_eq_zero.mp hx) (Prod.ext (sub_eq_zero.mp hy) (sub_eq_zero.mp hz))

def siteMap {M : Type*} (f : M → F) (x : Node M) : Node F := (x.1,x.2.1,f x.2.2)

theorem lift_from_models {M : Type*} (T : F ≃+ F) (A B : Rev M) (a b : F) (f : M → F)
    (hinj : Function.Injective f)
    (ha : ∀ x, f (A.run x) = T (f x) + a)
    (hb : ∀ x, f (B.run x) = T (f x) + b)
    {n : Nat} (h : HasCycle A B n) : HasCycle (affine T a) (affine T b) n := by
  refine cycle_map (siteMap f) ?_ ?_ h
  · intro x y e
    obtain ⟨r,s,a⟩ := x
    obtain ⟨u,v,b⟩ := y
    change (r,s,f a) = (u,v,f b) at e
    obtain ⟨er,es,ef⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    subst u; subst v
    rw [hinj ef]
  · intro x y e
    induction e with
    | idEdge r x => exact .idEdge r (f x)
    | marked0 x =>
      change Edge (affine T a) (affine T b) (L false (f x)) (R false (f (A.run x)))
      rw [ha]; exact .marked0 (f x)
    | marked1 x =>
      change Edge (affine T a) (affine T b) (L true (f x)) (R true (f (B.run x)))
      rw [hb]; exact .marked1 (f x)
    | cross0 x => exact .cross0 (f x)
    | inv _ ih => exact .inv ih

end OrderTwoSlit.SmallCubicModels
