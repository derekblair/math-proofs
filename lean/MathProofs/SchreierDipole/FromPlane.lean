import MathProofs.SchreierDipole.OneSite

namespace SchreierDipole.One
open Affine
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [Finite G] [IsMulCommutative (commutator G)]
  (H : Subgroup G) (x y : G)

omit [Finite G] in
theorem half (odd : ¬2 ∣ Nat.card (commutator G)) (t : Fiber H) :
    ∃ s : Fiber H, s+s = t := by
  obtain ⟨c,rfl⟩ := coord_surj H t
  let n := Nat.card (commutator G)
  have e : (n/2+1) + (n/2+1) = n+1 := by unfold n; omega
  refine ⟨coord H (c^(n/2+1)),?_⟩
  change coord H (c^(n/2+1) * c^(n/2+1)) = _
  rw [← pow_add,e,pow_succ,pow_card_eq_one',one_mul]

def Solved : Prop :=
  ∀ (F : Type u) [AddCommGroup F] [Finite F] (p : Plane F), Dyadic (edge p)

theorem one_site (done : Solved.{u}) (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (proper : Proper H x y) (odd : ¬2 ∣ Nat.card (commutator G))
    (h : Strip.Exact (periods H x y) (1,0,1)) : Dyadic (Edge H x y) := by
  have all (p : Site) : marked x y p ∈ stabilizerImage H := by
    have hx := (h 0 p).mpr (by simp [Strip.key])
    rw [sub_zero] at hx
    exact hx
  have mx : Abelianization.of x ∈ stabilizerImage H := by simpa [marked] using all (1,0)
  have my : Abelianization.of y ∈ stabilizerImage H := by simpa [marked] using all (0,1)
  have onto := home_onto H x y gen mx my
  obtain ⟨g,hg,eg⟩ := mx
  obtain ⟨k,hk,ek⟩ := my
  let r : H := ⟨g,hg⟩
  let s : H := ⟨k,hk⟩
  obtain ⟨a,ha⟩ := wrap_home H x y r x eg
  obtain ⟨b,hb⟩ := wrap_home H x y s y ek
  let p : Plane (Fiber H) :=
    { X := linear H r
      Y := linear H s
      a := a
      b := b
      comm := commutes H r s
      span := span H x y gen onto _ _ a b ha hb
      proper := by
        intro t
        have z := proper (home H x y t)
        rw [ha,hb] at z
        exact ⟨fun e => z.1 (congrArg _ e),fun e => z.2.1 (congrArg _ e),
          fun e => z.2.2 (congrArg _ e)⟩
      half := half H odd }
  have fw (c : ℕ) (t : Fiber H) : Edge H x y
      (false,home H x y t) (true,home H x y (forward p c t)) := by
    match c with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl (ha _))
    | _+2 => exact .inr (.inr (hb _))
  apply (done _ p).map (fun v => (v.1,home H x y v.2))
  · exact fun _ _ e => Prod.ext (Prod.mk.inj e).1 (home_inj H x y (Prod.mk.inj e).2)
  · rintro ⟨i,u⟩ ⟨j,v⟩
    simp only [edge]
    rintro (⟨rfl,rfl,c,rfl⟩|⟨rfl,rfl,c,rfl⟩)
    · exact fw _ _
    · exact edge_symm H x y (fw _ _)

end SchreierDipole.One
