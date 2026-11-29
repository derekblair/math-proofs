import BridgeRectangle
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
set_option linter.unusedSimpArgs false

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit OrderTwoReachableSquare

variable {F : Type} (A B V : Rev F)

def railOrbit (x y : F) : Prop := Orbit A.run x y

theorem rail_trans {x y z : F} (h : railOrbit A x y) (k : railOrbit A y z) : railOrbit A x z := by
  induction k with
  | base => exact h
  | forward u _ ih => exact .forward u ih
  | backward u _ ih => exact .backward u ih

theorem rail_symm {x y : F} (h : railOrbit A x y) : railOrbit A y x := by
  induction h with
  | base => exact .base
  | forward u _ ih => exact rail_trans A (.backward u .base) ih
  | backward u _ ih => exact rail_trans A (.forward u .base) ih

theorem rail_rev {x y : F} (h : railOrbit A x y) : railOrbit A x (A.rev y) :=
  .backward _ ((A.right y).symm ▸ h)

def signedRail (e : Bool) : Rev F := if e then A else A.inv

theorem signed_rail_commutes (e : Bool) (x : F) :
    (signedRail A e).run (A.run x)=A.run ((signedRail A e).run x) := by
  cases e
  · exact (A.left x).trans (A.right x).symm
  · rfl

theorem same_sign_on_rail (comm : ∀ z,B.run (A.run z)=A.run (B.run z))
    {x y : F} (e : Bool) (hx : B.run x=(signedRail A e).run x) (h : railOrbit A x y) :
    B.run y=(signedRail A e).run y := by
  induction h with
  | base => exact hx
  | forward u _ ih =>
    exact (comm u).trans ((congrArg A.run ih).trans (signed_rail_commutes A e u).symm)
  | backward u _ ih =>
    apply A.inj
    exact (comm u).symm.trans (ih.trans (signed_rail_commutes A e u))

theorem reverse_sign_on_rail (comm : ∀ z,B.run (A.run z)=A.run (B.run z))
    {x y : F} (e : Bool) (hx : B.run x=(signedRail A e).run x) (h : railOrbit A x y) :
    B.rev y=(signedRail A e).rev y := by
  cases e with
  | false =>
    change B.rev y=A.run y
    apply B.inj
    exact (B.right y).trans ((same_sign_on_rail A B comm false hx (.forward _ h)).trans (A.left y)).symm
  | true =>
    change B.rev y=A.rev y
    apply B.inj
    exact (B.right y).trans ((same_sign_on_rail A B comm true hx (rail_rev A h)).trans (A.right y)).symm

theorem reverse_preserves_rail (comm : ∀ z,B.run (A.run z)=A.run (B.run z))
    {x y : F} (e : Bool) (hx : B.run x=(signedRail A e).run x) (h : railOrbit A x y) :
    railOrbit A x (B.rev y) := by
  rw [reverse_sign_on_rail A B comm e hx h]
  cases e
  · exact .forward _ h
  · exact rail_rev A h

theorem conjugate_reverse (x : F) :
    V.run (B.rev x)=(conj B V).rev (V.run x) := by
  change V.run (B.rev x)=V.run (B.rev (V.rev (V.run x)))
  rw [V.left]

def back4 (x : F) : Fin 4 → F := fun i =>
    [x,B.rev x,B.rev (B.rev x),B.rev (B.rev (B.rev x))][i]

theorem back4_mem_rail (comm : ∀ z,B.run (A.run z)=A.run (B.run z))
    (x : F) (e : Bool) (hx : B.run x=(signedRail A e).run x) (i : Fin 4) :
    railOrbit A x (back4 B x i) := by
  have h0 : railOrbit A x x := .base
  have h1 := reverse_preserves_rail A B comm e hx h0
  have h2 := reverse_preserves_rail A B comm e hx h1
  have h3 := reverse_preserves_rail A B comm e hx h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem back4_injective (x : F) (h1 : B.rev x≠x)
    (h2 : B.rev (B.rev x)≠x) (h3 : B.rev (B.rev (B.rev x))≠x) :
    Function.Injective (back4 B x) := by
  have h21 : B.rev (B.rev x)≠B.rev x := fun e => h1 (B.inv.inj e)
  have h31 : B.rev (B.rev (B.rev x))≠B.rev x := fun e => h2 (B.inv.inj e)
  have h32 : B.rev (B.rev (B.rev x))≠B.rev (B.rev x) := fun e => h21 (B.inv.inj e)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [back4,h1,h2,h3,h21,h31,h32,Ne.symm h1,Ne.symm h2,Ne.symm h3,
      Ne.symm h21,Ne.symm h31,Ne.symm h32] at *

theorem moving_rail_c16 (x : F)
    (comm : ∀ z,B.run (A.run z)=A.run (B.run z))
    (commC : ∀ z,(conj B V).run (A.run z)=A.run ((conj B V).run z))
    (hB : B.run x=A.run x ∨ B.run x=A.rev x)
    (hC : (conj B V).run (V.run x)=A.run (V.run x) ∨
          (conj B V).run (V.run x)=A.rev (V.run x))
    (outside : ¬ railOrbit A x (V.run x))
    (h1 : B.rev x≠x) (h2 : B.rev (B.rev x)≠x) (h3 : B.rev (B.rev (B.rev x))≠x) :
    FullCycle A B V 16 := by
  let s := back4 B x
  let C := conj B V
  let t := back4 C (V.run x)
  have v (i : Fin 4) : V.run (s i)=t i := by
    fin_cases i
    · rfl
    · exact conjugate_reverse B V x
    ·
      change V.run (B.rev (B.rev x))=C.rev (C.rev (V.run x))
      rw [conjugate_reverse B V,conjugate_reverse B V]
    ·
      change V.run (B.rev (B.rev (B.rev x)))=C.rev (C.rev (C.rev (V.run x)))
      rw [conjugate_reverse B V,conjugate_reverse B V,conjugate_reverse B V]
  have hs : Function.Injective s := back4_injective B x h1 h2 h3
  have ht : Function.Injective t := by
    intro i j e
    exact hs (V.inj ((v i).trans (e.trans (v j).symm)))
  obtain ⟨e,hE⟩ : ∃ e : Bool, B.run x=(signedRail A e).run x := by
    rcases hB with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨f,hF⟩ : ∃ f : Bool, C.run (V.run x)=(signedRail A f).run (V.run x) := by
    rcases hC with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have so (i : Fin 4) : railOrbit A x (s i) := back4_mem_rail A B comm x e hE i
  have torb (i : Fin 4) : railOrbit A (V.run x) (t i) := back4_mem_rail A C commC _ f hF i
  have disj (i j : Fin 4) : s i≠t j := by
    intro eq
    apply outside
    exact rail_trans A (eq ▸ so i) (rail_symm A (torb j))
  have s0 : s 1=(signedRail A e).rev (s 0) := reverse_sign_on_rail A B comm e hE (so 0)
  have s1 : s 2=(signedRail A e).rev (s 1) := reverse_sign_on_rail A B comm e hE (so 1)
  have t0 : t 1=(signedRail A f).rev (t 0) := reverse_sign_on_rail A C commC f hF (torb 0)
  have t1 : t 2=(signedRail A f).rev (t 1) := reverse_sign_on_rail A C commC f hF (torb 1)
  have t2 : t 3=(signedRail A f).rev (t 2) := reverse_sign_on_rail A C commC f hF (torb 2)
  have hb : B.run (s 3)=s 2 := B.right _
  cases e <;> cases f
  · exact bridge_rect_11 A B V s t hs ht disj s0.symm s1.symm t0.symm t1.symm t2.symm hb (v 0) (v 3)
  · exact bridge_rect_10 A B V s t hs ht disj s0.symm s1.symm
      ((congrArg A.run t0).trans (A.right _))
      ((congrArg A.run t1).trans (A.right _)) ((congrArg A.run t2).trans (A.right _)) hb (v 0) (v 3)
  · exact bridge_rect_01 A B V s t hs ht disj
      ((congrArg A.run s0).trans (A.right _)) ((congrArg A.run s1).trans (A.right _))
      t0.symm t1.symm t2.symm hb (v 0) (v 3)
  · exact bridge_rect_00 A B V s t hs ht disj
      ((congrArg A.run s0).trans (A.right _)) ((congrArg A.run s1).trans (A.right _))
      ((congrArg A.run t0).trans (A.right _)) ((congrArg A.run t1).trans (A.right _))
      ((congrArg A.run t2).trans (A.right _)) hb (v 0) (v 3)

#print axioms moving_rail_c16
end OrderTwoFullSlits
