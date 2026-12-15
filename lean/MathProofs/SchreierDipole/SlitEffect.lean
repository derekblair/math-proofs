import MathProofs.SchreierDipole.SlitCheck
import MathProofs.SchreierDipole.RailEffect

/-! Two extra tests in the coinvariants. If one gain is double the
other there, two local steps on one row agree somewhere with one
on the other. The two bridge edges complete an octagon. -/
namespace SchreierDipole.Slit
open Affine

universe u
variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop} {v : Values F}
  (w : Window E .slit v)

def run (v : Values F) (i : ℕ) (a : F) := v.T a + offset v i

theorem double (i j : ℕ) (e : proj v (offset v i + offset v i - offset v j) = 0) :
    ∃ t, run v i (run v i t) = run v j t := by
  have z : proj v (v.T (offset v i) + offset v i - offset v j) = 0 := by
    simpa only [map_add,map_sub,invariant] using e
  obtain ⟨a,ha⟩ := (zero_iff _).mp z
  refine ⟨v.T.symm a,?_⟩
  simp only [run,AddEquiv.apply_symm_apply,map_add]
  rw [← sub_eq_iff_eq_add]
  calc
    _ = v.T a + (v.T (offset v i) + offset v i - offset v j) := by abel
    _ = a := ha

def Free (v : Values F) := ∀ i, i < 2 → ∀ t, run v i t ≠ t

include w

theorem bottom (free : Free v) (e : proj v (offset v 0 + offset v 0 - offset v 1) = 0) :
    Dyadic E := by
  obtain ⟨t,ht⟩ := double 0 1 e
  let a := run v 0 t
  let b := run v 1 t
  have h : E (false,w.site 0 a) (true,w.site 0 b) := by
    rw [show b = run v 0 a from ht.symm]
    exact w.up _ _ (by decide : 0 < Shape.slit.lamps)
  have ha : a ≠ t := free 0 (by decide) _
  have hb : b ≠ t := free 1 (by decide) _
  have hd : b ≠ a := fun eq => free 0 (by decide) a (ht.trans eq)
  refine simple_cycle w [((false,0),t),((true,0),a),((false,0),a),((true,0),b),
    ((false,0),b),((true,1),b),((false,1),t),((true,1),t)] 3
    (by simp [Shape.allowed]) ?_ (by decide) rfl
    (.cons (w.up 0 t (by decide)) (.cons (w.symm (w.stay _ _)) (.cons h
    (.cons (w.symm (w.stay _ _)) (.cons (w.east 0 _ rfl) (.cons (w.symm (w.up 1 t (by decide)))
    (.cons (w.stay _ _) (.cons (w.symm (w.east 0 _ rfl)) (.nil _)))))))))
  simp [ha,hb,Ne.symm ha,Ne.symm hb,Ne.symm hd]

theorem top (free : Free v) (e : proj v (offset v 1 + offset v 1 - offset v 0) = 0) :
    Dyadic E := by
  obtain ⟨t,ht⟩ := double 1 0 e
  let a := run v 1 t
  let b := run v 0 t
  have h : E (false,w.site 1 a) (true,w.site 1 b) := by
    rw [show b = run v 1 a from ht.symm]
    exact w.up _ _ (by decide : 1 < Shape.slit.lamps)
  have ha : a ≠ t := free 1 (by decide) _
  have hb : b ≠ t := free 0 (by decide) _
  have hd : b ≠ a := fun eq => free 1 (by decide) a (ht.trans eq)
  refine simple_cycle w [((false,0),t),((true,0),b),((false,0),b),((true,1),b),
    ((false,1),a),((true,1),a),((false,1),t),((true,1),t)] 3
    (by simp [Shape.allowed]) ?_ (by decide) rfl
    (.cons (w.up 0 t (by decide)) (.cons (w.symm (w.stay _ _)) (.cons (w.east 0 _ rfl)
    (.cons (w.symm h) (.cons (w.stay _ _) (.cons (w.symm (w.up 1 t (by decide)))
    (.cons (w.stay _ _) (.cons (w.symm (w.east 0 _ rfl)) (.nil _)))))))))
  simp [ha,hb,hd,Ne.symm ha,Ne.symm hb]

theorem avoid (h : ¬Dyadic E) (free : Free v) :
    ∀ r ∈ Shape.slit.targets, proj v (r.val v.f) ≠ 0 := by
  intro r hr
  simp only [Shape.targets,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simpa [Row.val,proj_offset] using
      (show proj v (offset v 0) ≠ 0 from fun e => by
        obtain ⟨t,ht⟩ := (zero_iff _).mp e
        exact free 0 (by decide) t ht)
  · simpa [Row.val,proj_offset] using
      (show proj v (offset v 1) ≠ 0 from fun e => by
        obtain ⟨t,ht⟩ := (zero_iff _).mp e
        exact free 1 (by decide) t ht)
  · simpa [Row.val,map_add,map_sub,proj_offset] using (mt (bottom w free) h)
  · simpa [Row.val,map_add,map_sub,proj_offset] using (mt (top w free) h)

theorem effect [Finite F] (root : Conclusion.{u} []) (h : ¬Dyadic E) (free : Free v)
    (half : ∀ t : F, ∃ s : F, s+s = t) :
    v.T (offset v 1 - offset v 0) = offset v 1 - offset v 0 := by
  let b : Bad .slit :=
    { v := v
      π := proj v
      inv := invariant v
      avoid := avoid w h free
      E := E
      w := w
      no := h }
  have two : Rail.Two (Coin v) := by
    apply Rail.odd_of_half
    intro t
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨a,rfl⟩ := half s
    exact ⟨proj v a,(map_add (proj v) a a).symm⟩
  have e : difference.val v.f = 0 := root b (Rail.odd_of_half half) two (by simp [Holds])
  simp only [difference,Row.val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,sub_eq_zero] at e
  let U := (12 : ℕ) • v.T
  have ho (i : ℕ) : offset v i = U (v.f i) := v.shifted 12 i
  have go (i : ℕ) : v.T (offset v i) = U (v.f (8+i)) := by
    rw [offset,← v.step,show 8+(96+i) = 96+(8+i) by omega]
    exact v.shifted 12 _
  rw [map_sub,go,go,ho,ho,← map_sub,← map_sub]
  exact congrArg U (sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans e))

end SchreierDipole.Slit
