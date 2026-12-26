import FrattiniRank
open Subgroup

namespace Higman
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
structure Cocycle (V W : Type*) [AddCommGroup V] [AddCommGroup W] where
  B : V →+ (V →+ W)
  vtwo : ∀ x : V, x + x = 0
  wtwo : ∀ x : W, x + x = 0

structure Ext (B : Cocycle V W) where
  v : V
  w : W

variable (B : Cocycle V W)
instance : One (Ext B) := ⟨⟨0,0⟩⟩
instance : Mul (Ext B) := ⟨fun x y => ⟨x.v+y.v,x.w+y.w+B.B x.v y.v⟩⟩
instance : Inv (Ext B) := ⟨fun x => ⟨x.v,x.w+B.B x.v x.v⟩⟩

@[ext] theorem Ext.ext' {x y : Ext B} (h₁ : x.v=y.v) (h₂ : x.w=y.w) : x=y := by
  cases x; cases y; simp_all

instance : Group (Ext B) where
  mul_assoc x y z := by
    apply Ext.ext'
    · exact add_assoc _ _ _
    · change (x.w+y.w+B.B x.v y.v)+z.w+B.B (x.v+y.v) z.v =
        x.w+(y.w+z.w+B.B y.v z.v)+B.B x.v (y.v+z.v)
      simp only [map_add, AddMonoidHom.add_apply]
      abel
  one_mul x := by
    apply Ext.ext'
    · change 0+x.v=x.v
      simp
    · change 0+x.w+B.B 0 x.v=x.w
      simp
  mul_one x := by
    apply Ext.ext' 
    · change x.v+0=x.v
      simp
    · change x.w+0+B.B x.v 0=x.w
      simp
  inv_mul_cancel x := by
    apply Ext.ext'
    · exact B.vtwo _
    · change x.w+B.B x.v x.v+x.w+B.B x.v x.v=0
      calc
        _ = (x.w+x.w)+(B.B x.v x.v+B.B x.v x.v) := by abel
        _ = 0 := by rw [B.wtwo, B.wtwo, add_zero]

def projection : Ext B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.v
  map_one' := rfl
  map_mul' _ _ := rfl

def central : Multiplicative W →* Ext B where
  toFun w := ⟨0,w.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := by
    apply Ext.ext'
    · exact (zero_add 0).symm
    · change _ = (_ + _) + B.B 0 0
      simp

theorem central_comm (w : Multiplicative W) (x : Ext B) :
    central B w * x = x * central B w := by
  apply Ext.ext'
  · change 0+x.v=x.v+0
    simp
  · change w.toAdd+x.w+B.B 0 x.v=x.w+w.toAdd+B.B x.v 0
    simp [add_comm]

theorem square (x : Ext B) :
    x^2=central B (Multiplicative.ofAdd (B.B x.v x.v)) := by
  rw [pow_two]
  apply Ext.ext'
  · exact B.vtwo _
  · change x.w+x.w+B.B x.v x.v=B.B x.v x.v
    rw [B.wtwo,zero_add]

theorem central_eq_ker : (central B).range=(projection B).ker := by
  ext x
  change (∃ w, central B w=x) ↔ Multiplicative.ofAdd x.v=1
  constructor
  · rintro ⟨w,rfl⟩
    rfl
  · intro h
    refine ⟨Multiplicative.ofAdd x.w, Ext.ext' B ?_ rfl⟩
    exact (congrArg Multiplicative.toAdd h).symm


theorem extPGroup : IsPGroup 2 (Ext B) := by
  intro x
  refine ⟨2, ?_⟩
  change x^4=1
  rw [show (4:ℕ)=2*2 by decide, pow_mul, square B x, ← map_pow]
  rw [← (central B).map_one]
  apply congrArg (central B)
  rw [pow_two]
  exact B.wtwo _

theorem central_injective : Function.Injective (central B) := fun _ _ h => congrArg Ext.w h

theorem projection_surjective : Function.Surjective (projection B) :=
  fun x => ⟨⟨x.toAdd,0⟩, rfl⟩

theorem central_le_center : (central B).range ≤ center (Ext B) := by
  rintro x ⟨w,rfl⟩
  exact mem_center_iff.mpr fun y => (central_comm B w y).symm

theorem commutator_mem_center (x y : Ext B) : x*y*x⁻¹*y⁻¹ ∈ center (Ext B) := by
  apply central_le_center B
  rw [central_eq_ker]
  change projection B (x*y*x⁻¹*y⁻¹)=1
  simp only [map_mul,map_inv]
  calc
    _ = (projection B y) * ((projection B x) * ((projection B x)⁻¹)) *
      ((projection B y)⁻¹) := by ac_rfl
    _ = 1 := by simp

theorem frattini_eq [Finite (Ext B)]
    (hV : frattini (Multiplicative V) = ⊥)
    (hspan : Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (B.B v v)) = ⊤) :
    frattini (Ext B) = (central B).range := by
  apply le_antisymm
  · rw [central_eq_ker, ← MonoidHom.comap_bot, ← hV]
    exact frattini_le_comap_frattini_of_surjective (projection_surjective B)
  · rw [← Subgroup.map_top, ← hspan, MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨y,⟨v,rfl⟩,rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← square B (⟨v,0⟩ : Ext B)]
    exact FrattiniRank.frattini_pow_mem (extPGroup B) _

theorem frattini_zmod_coordinates (ι : Type*) : frattini (Multiplicative (ι → ZMod 2)) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  apply funext
  intro i
  let q : Multiplicative (ι → ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun a => Multiplicative.ofAdd (a.toAdd i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hq : Function.Surjective q := fun a => ⟨Multiplicative.ofAdd (fun _ => a.toAdd),rfl⟩
  let : Fact (Nat.Prime (Nat.card (Multiplicative (ZMod 2)))) := ⟨by
    change (Nat.card (ZMod 2)).Prime
    rw [Nat.card_eq_fintype_card, ZMod.card]
    exact Nat.prime_two⟩
  have hbot : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    refine ⟨bot_ne_top, fun s hs => ?_⟩
    exact (s.eq_bot_or_eq_top_of_prime_card).resolve_left (ne_of_gt hs)
  exact frattini_le_coatom (isCoatom_comap_of_surjective hq hbot) hx


variable {B C : Cocycle V W} [Finite (Ext B)] [Finite (Ext C)]

theorem induced_equivalence (e : Ext B ≃* Ext C)
    (hV : frattini (Multiplicative V) = ⊥)
    (hB : Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (B.B v v)) = ⊤)
    (hC : Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (C.B v v)) = ⊤) :
    ∃ (f : V ≃+ V) (g : W ≃+ W), ∀ v, g (B.B v v) = C.B (f v) (f v) := by
  have hF : map e.toMonoidHom (frattini (Ext B)) = frattini (Ext C) := by
    apply le_antisymm
    · exact map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.surjective)
    · have h : map e.symm.toMonoidHom (frattini (Ext C)) ≤ frattini (Ext B) :=
        map_le_iff_le_comap.mpr (frattini_le_comap_frattini_of_surjective e.symm.surjective)
      have hh := map_mono (f := e.toMonoidHom) h
      have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext e.apply_symm_apply
      rwa [map_map, he, Subgroup.map_id] at hh
  have hr : map e.toMonoidHom (central B).range = (central C).range := by
    rwa [← frattini_eq B hV hB, ← frattini_eq C hV hC]
  have hk : map e.toMonoidHom (projection B).ker = (projection C).ker := by
    rwa [← central_eq_ker, ← central_eq_ker]
  let eb := QuotientGroup.quotientKerEquivOfRightInverse (projection B)
      (fun x => (⟨x.toAdd,0⟩ : Ext B)) (fun _ => rfl)
  let ec := QuotientGroup.quotientKerEquivOfRightInverse (projection C)
      (fun x => (⟨x.toAdd,0⟩ : Ext C)) (fun _ => rfl)
  let fv := eb.symm.trans ((QuotientGroup.congr _ _ e hk).trans ec)
  let gw := (MonoidHom.ofInjective (central_injective B)).trans <|
    (e.subgroupMap (central B).range).trans <|
      (MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective (central_injective C)).symm
  refine ⟨fv.toAdditive, gw.toAdditive, ?_⟩
  intro v
  let x : Ext B := ⟨v,0⟩
  have hv : fv (Multiplicative.ofAdd v) = projection C (e x) := rfl
  have hw (w : Multiplicative W) : central C (gw w) = e (central B w) := by
    change central C ((MonoidHom.ofInjective (central_injective C)).symm _) = _
    exact congrArg Subtype.val ((MonoidHom.ofInjective (central_injective C)).apply_symm_apply _)
  have hs : e x ^ 2 = central C (gw (Multiplicative.ofAdd (B.B v v))) := by
    rw [hw, ← map_pow, square B x]
  rw [square C] at hs
  have hj := (central_injective C hs).symm
  change gw (Multiplicative.ofAdd (B.B v v)) = Multiplicative.ofAdd (C.B (e x).v (e x).v) at hj
  exact hj


theorem card_ext (B' : Cocycle V W) [Finite V] [Finite W] : Nat.card (Ext B') = Nat.card V * Nat.card W := by
  exact (Nat.card_congr (show Ext B' ≃ V × W from
    { toFun := fun x => (x.v,x.w)
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl })).trans (Nat.card_prod V W)

theorem induced_GL_equivalence (m n : ℕ)
    {B C : Cocycle (Fin m → ZMod 2) (Fin n → ZMod 2)}
    [Finite (Ext B)] [Finite (Ext C)] (e : Ext B ≃* Ext C)
    (hB : Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (B.B v v)) = ⊤)
    (hC : Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (C.B v v)) = ⊤) :
    ∃ (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
      (g : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)),
      ∀ v, g (B.B v v) = C.B (f v) (f v) := by
  obtain ⟨f,g,h⟩ := induced_equivalence e (frattini_zmod_coordinates _) hB hC
  exact ⟨f.toLinearEquiv (ZMod.map_smul f.toAddMonoidHom),
    g.toLinearEquiv (ZMod.map_smul g.toAddMonoidHom),h⟩

end Higman
