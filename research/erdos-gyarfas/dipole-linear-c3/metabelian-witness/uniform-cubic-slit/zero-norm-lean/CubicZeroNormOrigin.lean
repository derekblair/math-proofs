import CubicZeroNormActual

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

def norm3 (z : F) := z + T z + T (T z)

theorem norm3_rebase (o z : F) :
    norm3 T (rebase T o z) = norm3 T z + dev T o := by
  simp only [norm3,rebase,dev,cub,map_add,map_sub]
  abel

/-- A callback-free local-origin instance: both shifts have the same norm
    and that norm is the cubic deviation of the origin displacement. -/
theorem origin_zero_norm_c32 {a b s : F}
    (half : Function.Bijective (fun x : F => x+x))
    (ha : ∀ x, T x - x ≠ a) (hb : ∀ x, T x - x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (na : norm3 T a = dev T s) (nb : norm3 T b = dev T s)
    (start : Fin 5 → fixed T)
    (hstart : Function.Injective (fun i => difference (restrictT T) (start i))) :
    HasCycle (affine T a) (affine T b) 32 := by
  have eq_norm (z : F) : dev T z = T (norm3 T z) - norm3 T z := by
    simp only [norm3,dev,cub,map_add]
    abel
  have hs : dev T a = T (dev T s) - dev T s := by rw [eq_norm,na]
  have hd : cub T (b-a) = b-a := by
    apply sub_eq_zero.mp
    change dev T (b-a) = 0
    have h0 : norm3 T (b-a) = norm3 T b - norm3 T a := by
      simp only [norm3,map_sub]; abel
    rw [eq_norm,h0,na,nb,sub_self,map_zero,sub_self]
  obtain ⟨ma,mb⟩ := fixed_rebase T hd hs
  let a' : fixed T := ⟨rebase T (-s) a,ma⟩
  let b' : fixed T := ⟨rebase T (-s) b,mb⟩
  have nonImage (z : F) (hz : ∀ x, T x-x ≠ z)
      (mz : rebase T (-s) z ∈ fixed T) :
      ∀ x : fixed T, difference (restrictT T) x ≠ (⟨rebase T (-s) z,mz⟩ : fixed T) := by
    intro x hx
    have hv : T (x : F) - x = rebase T (-s) z := congrArg Subtype.val hx
    apply hz ((x : F)-(-s))
    rw [map_sub]
    calc
      _ = (T (x : F) - x) - T (-s) + (-s) := by abel
      _ = _ := by rw [hv]; simp only [rebase]; abel
  have hsub : rebase T (-s) b - rebase T (-s) a = b-a := by simp only [rebase]; abel
  have hne' : restrictT T (b'-a') ≠ b'-a' := by
    intro e
    have ev : T (rebase T (-s) b - rebase T (-s) a) = rebase T (-s) b - rebase T (-s) a :=
      congrArg Subtype.val e
    exact hne (hsub ▸ ev)
  have nz (z : F) (hz : norm3 T z = dev T s) (mz : rebase T (-s) z ∈ fixed T) :
      restrictT T (restrictT T (⟨rebase T (-s) z,mz⟩ : fixed T)) =
        -((⟨rebase T (-s) z,mz⟩ : fixed T) + restrictT T ⟨rebase T (-s) z,mz⟩) := by
    have he : norm3 T (rebase T (-s) z) = 0 := by
      rw [norm3_rebase,hz]
      simp only [dev,cub,map_neg]
      abel
    apply Subtype.ext
    change T (T (rebase T (-s) z)) = -(rebase T (-s) z + T (rebase T (-s) z))
    simp only [norm3] at he
    calc
      _ = ((rebase T (-s) z + T (rebase T (-s) z)) + T (T (rebase T (-s) z))) -
          (rebase T (-s) z + T (rebase T (-s) z)) := by abel
      _ = _ := by rw [he,zero_sub]
  apply lift_fixed_cycle T ma mb
  exact zero_norm_c32_five_image (restrictT T) a' b' (cube_restrict T)
    (nz a na ma) (nz b nb mb) (nonImage a ha ma) (nonImage b hb mb) hne'
    (fixed_halving T half).1 start hstart

#print axioms norm3_rebase
#print axioms origin_zero_norm_c32
end OrderTwoSlit
