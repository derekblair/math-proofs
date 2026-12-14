import MathProofs.SchreierDipole.FaceSpan
namespace SchreierDipole.Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] {H : Subgroup G} {x y : G}
  [IsMulCommutative (commutator G)]

theorem mark_eq (x y : G) {r t : G} (h : Abelianization.of r = Abelianization.of t) :
    mark H x y r = mark H x y t := by
  let c : commutator G := ⟨t⁻¹*r,by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩
  have e := congrArg (fun a : commutator G => (a : G)) (mul_comm c (face x y))
  change t⁻¹*r*(face x y : G) = (face x y : G)*(t⁻¹*r) at e
  unfold mark
  congr 1
  apply Subtype.ext
  simp only [conjugate]
  calc
    _ = t * (t⁻¹*r*(face x y : G)) * r⁻¹ := by group
    _ = _ := by rw [e];group

theorem reverse (g : G) : mark H y x (g*x⁻¹*y) = -mark H x y g := by
  change coord H (conjugate _ _) = coord H (conjugate g (face x y))⁻¹
  congr 1
  apply Subtype.ext
  simp only [conjugate,face,Subgroup.coe_inv]
  group

theorem klein [Finite G] (root : Reject.{u} [])
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (odd : ¬2 ∣ Nat.card (commutator G)) (ab : ¬commutator G ≤ H)
    (m : Strip.Exact (periods H x y) (2,0,2)) : Dyadic (Edge H x y) := by
  by_contra no
  have m' : Strip.Exact (periods H y x) (2,0,2) := by
    intro p q
    have e : q - p ∈ periods H y x ↔ Palette.flip q - Palette.flip p ∈ periods H x y := by
      change marked y x _ ∈ stabilizerImage H ↔ marked x y _ ∈ stabilizerImage H
      rw [show marked y x (q-p) = marked x y (Palette.flip q - Palette.flip p) from mul_comm _ _]
    rw [e,m]
    simp [Strip.key,Palette.flip,and_comm]
  have no' : ¬Dyadic (Edge H y x) := by
    intro h
    apply no
    apply h.map id Function.injective_id
    rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;> simp [Edge,or_comm]
  have yy := m' 0 (2,0)
  have xx := m 0 (2,0)
  rw [sub_zero] at xx yy
  obtain ⟨s⟩ := returns H x y (xx.mpr (by decide))
  obtain ⟨t⟩ := returns H y x (yy.mpr (by decide))
  have h := rigid s root gen (four_exact (.inl rfl) m) odd no
  have k := rigid t root (by rw [Set.pair_comm];exact gen) (four_exact (.inl rfl) m') odd no'
  obtain ⟨g,hg⟩ := nonzero gen ab
  have e : mark H x y (g*y) = mark H x y g := by
    apply neg_injective
    rw [← reverse,← reverse]
    have he : Abelianization.of (g*y*x⁻¹*y) = Abelianization.of (g*x⁻¹*y*y) := by
      simp only [map_mul]; ac_rfl
    rw [mark_eq y x he]
    simpa using (k.2.1 (g*x⁻¹*y*y)).symm
  have a := (h.2.2 g).2.resolve_left hg
  have b := (h.2.2 (g*y)).2.resolve_left (by rwa [e])
  rw [s.uy,h.2.1,e,a,zero_add] at b
  exact hg (odd_of_half (One.half H odd) _ b)

end SchreierDipole.Rail
