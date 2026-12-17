import MathProofs.SchreierDipole.Generated

/-! Final marked quotient. In the two-row chart the second switch
is either a reflection, giving a square, or a translation. -/
namespace SchreierDipole.Slit
open Affine Rail
open scoped IsMulCommutative

universe u
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
    {H : Subgroup G} {x y : G}

theorem order_two [Finite G] (root : Conclusion.{u} [])
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (proper : Proper H x y)
    (odd : ¬2 ∣ Nat.card (commutator G)) (ab : ¬commutator G ≤ H)
    (m : Strip.Exact (periods H x y) (1,0,2)) : Dyadic (Edge H x y) := by
  by_contra no
  obtain ⟨s⟩ := rows m
  have half := One.half H odd
  have two := odd_of_half half
  have linear := s.trivial root m proper gen odd no
  have step (g : G) (t r : Fiber H) (e : t+s.u g = r) :
      Edge H x y (false,site H x y g t) (true,site H x y g r) :=
    .inr (.inl (by rw [s.step,linear,e]))
  have link (g : G) : Signed (s.u (g*y)) (s.u g) :=
    signs (s.window m g) _ _ (s.nz proper _) (s.nz proper _) two (step g) (step (g*y)) no
  obtain ⟨g,hg⟩ := nonzero gen ab
  have neg : s.u (g*y) = -s.u g :=
    (link g).resolve_left (fun e => hg ((s.changed g).symm.trans (sub_eq_zero.mpr e)))
  let a := s.u g
  have all := s.uniform gen link g
  have span := s.span gen g all
  obtain ⟨V,c,hc⟩ := across m g
  have relation : V (s.u (g*y*y)) = a := by
    have e := congrArg (move H x) (hc 0)
    rw [s.step,s.step,hc,linear,linear,map_zero,zero_add,zero_add] at e
    have r := site_inj _ _ _ _ e
    rw [add_comm c,add_right_cancel_iff] at r
    exact r
  have act : Signed (V a) a := by
    rcases all (g*y*y) with h|h
    · rw [h] at relation
      exact .inl relation
    · rw [h,map_neg] at relation
      exact .inr (neg_eq_iff_eq_neg.mp relation)
  let w := s.window m g
  have cross (t : Fiber H) : Edge H x y (false,w.site 1 t) (true,w.site 0 (V t+c)) :=
    .inr (.inr ((move_site H x y (g*y) y t).trans (hc t)))
  apply no
  rcases dichotomy a span V act with pos | rev
  · apply finish w a c (s.nz proper _) two _ (step g)
    · exact fun t r e => step (g*y) t r (by rw [neg]; exact e)
    · intro t r e
      simpa only [pos t,e] using cross t
    · exact fun h => span (three a h) (.inr (.inl rfl)) c
  · obtain ⟨t,ht⟩ := half c
    apply square w t
    have e := cross t
    rw [rev,← ht,neg_add_cancel_left] at e
    exact e

end SchreierDipole.Slit
