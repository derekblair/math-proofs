import MathProofs.SchreierDipole.Strip
import MathProofs.SchreierDipole.RailCheck

namespace SchreierDipole.Rail
open Affine
universe u

-- Start 0, rails [0, 1, 4, 2, 5, 0, 1, 5, 2, 4]
theorem belt : Step .rail ⟨[3],[11]⟩ [⟨[0],[]⟩,⟨[0,11],[]⟩,⟨[0,11],[19]⟩,⟨[],[3]⟩,⟨[],[3]⟩] :=
  step_of_word 0 [⟨true,0,⟨[],[]⟩⟩,⟨false,1,⟨[],[]⟩⟩,⟨true,1,⟨[],[]⟩⟩,⟨false,0,⟨[],[88]⟩⟩,⟨true,2,⟨[],[88]⟩⟩,⟨false,3,⟨[],[88,99]⟩⟩,⟨true,3,⟨[],[88,99]⟩⟩,⟨false,1,⟨[],[88,99]⟩⟩,⟨true,0,⟨[],[88,99]⟩⟩,⟨false,0,⟨[],[88,99]⟩⟩,⟨true,1,⟨[],[107]⟩⟩,⟨false,1,⟨[],[107]⟩⟩,⟨true,3,⟨[],[107]⟩⟩,⟨false,3,⟨[],[107]⟩⟩,⟨true,2,⟨[99],[107]⟩⟩]
    ⟨[99],[107]⟩ 12 [(0,11),(1,11),(1,11),(1,11),(3,13),(3,13),(3,12),(2,11),(2,11),(2,11),(2,11)] 4 (by decide +kernel)


variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop} {v : Values F}

theorem avoid (w : Window E .rail v) (h : ¬Dyadic E) :
    ∀ r ∈ Shape.rail.targets, proj v (r.val v.f) ≠ 0 := by
  intro r m e
  apply h
  simp only [Shape.targets,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · simp only [Row.val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,sub_zero] at e
    rw [← proj_offset] at e
    obtain ⟨t,ht⟩ := (zero_iff _).mp e
    have a : E (false,w.site 0 t) (true,w.site 1 t) := by
      simpa only [ht] using (show E (false,w.site 0 t)
        (true,w.site 1 (v.T t + offset v 0)) from w.up 0 t (by decide))
    have b : E (false,w.site 1 t) (true,w.site 0 t) := by
      simpa only [add_zero] using (show E (false,w.site 1 t)
        (true,w.site 0 (t+0)) from w.up 1 t (by decide))
    exact cycle w [((false,0),t),((true,1),t),((false,1),t),((true,0),t)] 2
      (by simp [Shape.allowed]) (by simp) (by decide) rfl
      (.cons a (.cons (w.symm (w.stay _ _)) (.cons b (.cons (w.symm (w.stay _ _)) (.nil _)))))
  · simp only [Row.val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,sub_zero,map_add] at e
    rw [← proj_offset,← proj_offset v 3,← map_add] at e
    obtain ⟨t,ht⟩ := (zero_iff _).mp e
    let s := v.T t + offset v 2
    have a : E (false,w.site 2 t) (true,w.site 3 s) := w.up 2 t (by decide)
    have b : E (false,w.site 3 s) (true,w.site 2 t) := by
      rw [← add_assoc] at ht
      simpa only [ht] using (show E (false,w.site 3 s)
        (true,w.site 2 (v.T t + offset v 2 + offset v 3)) from w.up 3 s (by decide))
    exact cycle w [((false,2),t),((true,3),s),((false,3),s),((true,2),t)] 2
      (by simp [Shape.allowed]) (by simp) (by decide) rfl
      (.cons a (.cons (w.symm (w.stay _ _)) (.cons b (.cons (w.symm (w.stay _ _)) (.nil _)))))

theorem odd_of_half [Finite F] (half : ∀ t : F, ∃ s : F, s+s = t) : Two F := by
  have inj := Finite.injective_iff_surjective.mpr
    (show Function.Surjective (fun s : F => s+s) from half)
  exact fun t ht => inj (ht.trans (zero_add _).symm)

theorem effect [Finite F] (root : Reject.{u} []) (w : Window E .rail v) (h : ¬Dyadic E)
    (half : ∀ t : F, ∃ s : F, s+s = t) :
    offset v 0 ≠ 0 ∧ offset v 2 = offset v 0 + offset v 3 ∧
      (v.T (offset v 3) = offset v 3 → offset v 3 = 0 ∨ offset v 0 + offset v 3 = 0) := by
  let b : Bad .rail :=
    { v := v
      π := proj v
      inv := invariant v
      avoid := avoid w h
      E := E
      w := w
      no := h }
  have two : Two (Coin v) := by
    apply odd_of_half
    intro t
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨a,rfl⟩ := half s
    exact ⟨proj v a,(map_add (proj v) a a).symm⟩
  have e : charge.val v.f = 0 := root b (odd_of_half half) two (by simp [Holds])
  simp only [charge,Row.val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    sub_eq_zero] at e
  have nz : v.f 0 ≠ 0 := by
    intro he
    exact avoid w h ⟨[0],[]⟩ (by simp [Shape.targets]) (by simp [Row.val,he])
  let U := (12 : ℕ) • v.T
  have ho (i : ℕ) : offset v i = U (v.f i) := v.shifted 12 i
  refine ⟨by rw [ho]; exact fun r => nz (U.injective (r.trans (map_zero U).symm)),
    by rw [ho,ho,ho,e,map_add],fun he => ?_⟩
  have s : v.f 11 = v.f 3 := by
    apply U.injective
    rw [← ho,← ho,← he,offset,offset,show 96+11 = 8+(96+3) by decide,v.step]
  have t : v.f 19 = v.f 3 := by
    calc
      _ = v.T (v.f 11) := v.step _
      _ = v.T (v.f 3) := by rw [s]
      _ = v.f 3 := (v.step 3).symm.trans s
  have result : v.f 3 = 0 ∨ v.f 0 + v.f 3 = 0 := by
    by_contra bad
    apply belt b
    · change Row.val _ v.f = 0
      simp [Row.val,s]
    · intro r hr
      change r.val v.f ≠ 0
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl <;>
        simp [Row.val,t,s,nz,show v.f 3 ≠ 0 from fun a => bad (.inl a),
          show v.f 0 + v.f 3 ≠ 0 from fun a => bad (.inr a)]
  rw [ho,ho,← map_add]
  rcases result with r|r
  · exact .inl (by rw [r,map_zero])
  · exact .inr (by rw [r,map_zero])

end SchreierDipole.Rail
