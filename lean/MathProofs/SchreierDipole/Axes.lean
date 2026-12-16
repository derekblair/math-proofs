import MathProofs.SchreierDipole.Orbit

namespace SchreierDipole.One
open Affine

universe u
variable {F : Type u} [AddCommGroup F]

structure Axis where
  {Q : Type u}
  [grp : AddCommGroup Q]
  v : Values Q
  nz : v.f 0 ≠ 0
  two : ∀ a : Q, a+a = 0 → a = 0
  free : ∀ a : Q, v.T a = a → a = 0

attribute [instance] Axis.grp

structure Board where
  x : Axis.{u}
  y : Axis.{u}
  z : Axis.{u}

structure Projection (p : Plane F) (g : Board.{u}) where
  x : F → g.x.Q
  y : F → g.y.Q
  z : F → g.z.Q
  joint : ∀ a b c, ∃ t, x t = a ∧ y t = b ∧ z t = c
  xa : ∀ t, x (p.X t + p.a) = x t + g.x.v.f 96
  xb : ∀ t, x (p.Y t + p.b) = g.x.v.T (x t)
  ya : ∀ t, y (p.X t + p.a) = g.y.v.T (y t)
  yb : ∀ t, y (p.Y t + p.b) = y t + g.y.v.f 96
  za : ∀ t, z (p.X t + p.a) = g.z.v.T (z t) + g.z.v.f 96
  zb : ∀ t, z (p.Y t + p.b) = g.z.v.T (z t)

abbrev axis (V : AddAut F) (a : F) (ha : a ≠ 0) (two : ∀ t : F, t+t = 0 → t = 0)
    (free : Function.Injective (delta V)) : Axis.{u} where
  v := values V (fun _ => a)
  nz := by
    intro h
    have e := (values V (fun _ => a)).shifted 12 0
    rw [h,map_zero] at e
    exact ha ((offset_values V (fun _ => a) 0 (by decide)).symm.trans e)
  two := two
  free t ht := by
    apply free
    rw [map_zero]
    exact sub_eq_zero.mpr ht

variable [Finite F]

theorem coordinates (p : Plane F) : ∃ g : Board.{u}, Nonempty (Projection p g) := by
  obtain ⟨⟨A⟩,⟨B⟩,⟨C⟩⟩ := p.factors
  have two (D : F →+ F) (a : F ⧸ D.range) (ha : a+a = 0) : a = 0 := by
    have sur : Function.Surjective (fun t : F ⧸ D.range => t+t) := by
      intro q
      obtain ⟨t,rfl⟩ := onto D q
      obtain ⟨s,rfl⟩ := p.half t
      exact ⟨π D s,(map_add _ _ _).symm⟩
    exact finite_flip sur (ha.trans (zero_add _).symm)
  let x := axis A.V _ p.x_nonzero (two _) A.free
  let y := axis B.V _ p.y_nonzero (two _) B.free
  let z := axis C.V _ p.z_nonzero (two _) C.free
  have hx : x.v.f 96 = π p.dx p.a := offset_values A.V (fun _ => π p.dx p.a) 0 (by decide)
  have hy : y.v.f 96 = π p.dy p.b := offset_values B.V (fun _ => π p.dy p.b) 0 (by decide)
  have hz : z.v.f 96 = π p.dz (p.a-p.b) :=
    offset_values C.V (fun _ => π p.dz (p.a-p.b)) 0 (by decide)
  obtain ⟨a,ha⟩ := A.solve (π p.dx p.b)
  obtain ⟨b,hb⟩ := B.solve (π p.dy p.a)
  obtain ⟨c,hc⟩ := C.solve (π p.dz p.b)
  change A.V a - a = _ at ha
  change B.V b - b = _ at hb
  change C.V c - c = _ at hc
  refine ⟨⟨x,y,z⟩,⟨⟨fun t => π p.dx t + a, fun t => π p.dy t + b,
    fun t => π p.dz t + c,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u v w
    obtain ⟨t,h1,h2,h3⟩ := p.joint A B C (u-a) (v-b) (w-c)
    exact ⟨t,by rw [h1,sub_add_cancel],by rw [h2,sub_add_cancel],by rw [h3,sub_add_cancel]⟩
  · intro t
    change π p.dx _ + a = _ + x.v.f 96
    rw [hx,map_add,p.x_id]
    abel
  · intro t
    change π p.dx _ + a = A.V (π p.dx t + a)
    rw [map_add,A.lift,map_add,← ha]
    abel
  · intro t
    change π p.dy _ + b = B.V (π p.dy t + b)
    rw [map_add,B.lift,map_add,← hb]
    abel
  · intro t
    change π p.dy _ + b = _ + y.v.f 96
    rw [hy,map_add,p.y_id]
    abel
  · intro t
    change π p.dz _ + c = C.V (π p.dz t + c) + z.v.f 96
    rw [hz,map_add,p.z_id,C.lift,map_add,map_sub,← hc]
    abel
  · intro t
    change π p.dz _ + c = C.V (π p.dz t + c)
    rw [map_add,C.lift,map_add,← hc]
    abel

end SchreierDipole.One
