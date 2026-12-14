import MathProofs.SchreierDipole.Window
import MathProofs.SchreierDipole.Cosets

/-! The quotient by the image of I − T detects fixed points.
At positive slope and in the band a fixed point supplies a short cycle. -/
namespace SchreierDipole.Affine

universe u
variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop}
  {d : Shape} {v : Values F}

def diff (v : Values F) : F →+ F := AddMonoidHom.id F - v.T.toAddMonoidHom

abbrev Coin (v : Values F) := F ⧸ (diff v).range
def proj (v : Values F) : F →+ Coin v := QuotientAddGroup.mk' _

theorem zero_iff (v : Values F) {a : F} : proj v a = 0 ↔ ∃ t, v.T t + a = t := by
  change QuotientAddGroup.mk a = (0 : Coin v) ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_range]
  exact exists_congr fun t => by
    change t - v.T t = a ↔ _
    rw [sub_eq_iff_eq_add',eq_comm]

theorem invariant (v : Values F) (t : F) : proj v (v.T t) = proj v t := by
  symm
  rw [← sub_eq_zero, ← map_sub, zero_iff]
  exact ⟨t,by abel⟩

abbrev offset (v : Values F) (i : ℕ) := v.f (96+i)

theorem proj_offset (v : Values F) (i : ℕ) : proj v (offset v i) = proj v (v.f i) := by
  have go (j : ℕ) : proj v (v.f (8*j+i)) = proj v (v.f i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Nat.add_comm (8*j), Nat.add_assoc, v.step, invariant, ih]
  exact go 12

abbrev Place (F : Type u) := (Bool × ℕ) × F

def realize (w : Window E d v) (p : Place F) : Vertex S :=
  (p.1.1,w.site p.1.2 p.2)

theorem simple_cycle (w : Window E d v) (l : List (Place F)) (n : ℕ)
    (bound : ∀ p ∈ l, d.allowed p.1.1 p.1.2)
    (hn : l.Nodup) (hk : 2 ≤ n) (hl : l.length = 2^n)
    {x : Vertex S} (hw : Walk E x (l.map (realize w)) x) : Dyadic E := by
  refine ⟨n,hk,x,_,hw,?_,by simpa using hl⟩
  clear hw hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.nodup_cons] at hn
    rw [List.forall_mem_cons] at bound
    refine ⟨?_,ih bound.2 hn.2⟩
    intro m
    obtain ⟨q,hq,e⟩ := List.mem_map.mp m
    obtain ⟨hb,he⟩ := Prod.mk.inj e.symm
    obtain ⟨hi,ha⟩ := w.sep (b := p.1.1) bound.1
      (by rw [hb]; exact bound.2 q hq) he
    exact hn.1 ((show q = p from (Prod.ext (Prod.ext hb hi) ha).symm) ▸ hq)

theorem cycle (w : Window E d v) (l : List (Place F)) (n : ℕ)
    (ha : ∀ p ∈ l, d.allowed p.1.1 p.1.2)
    (hn : (l.map Prod.fst).Nodup) (hk : 2 ≤ n) (hl : l.length = 2^n)
    {x : Vertex S} (hw : Walk E x (l.map (realize w)) x) : Dyadic E := by
  refine ⟨n,hk,x,_,hw,?_, by simpa using hl⟩
  clear hw hl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons] at hn ⊢
    rw [List.forall_mem_cons] at ha
    refine ⟨?_,ih ha.2 hn.2⟩
    intro mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    obtain ⟨hb,hs⟩ := Prod.mk.inj eq.symm
    have e := w.sep ha.1 (hb.symm ▸ ha.2 q hq) hs
    exact hn.1 (List.mem_map.mpr ⟨q,hq,(Prod.ext hb e.1).symm⟩)

theorem square (w : Window E .rise v) (i : ℕ) (hi : i < 4)
    (h : proj v (offset v i) = 0) : Dyadic E := by
  obtain ⟨t,ht⟩ := (zero_iff _).mp h
  have up : E (false, w.site i t) (true, w.site (i+2) t) := by
    simpa only [ht] using (show E (false,w.site i t)
      (true,w.site (i+2) (v.T t + offset v i)) from w.up i t hi)
  refine cycle w [((false,i),t),((true,i+2),t),((false,i+1),t),((true,i+1),t)]
    2 ?_ ?_ (by decide) rfl
    (.cons up (.cons (w.symm (w.east (i+1) t rfl)) (.cons (w.stay _ _)
      (.cons (w.symm (w.east i t rfl)) (.nil _)))))
  · simp [Shape.allowed]; omega
  · simp

theorem octagon (w : Window E .rise v) (i : ℕ) (hi : i < 2)
    (h : proj v (offset v i + offset v (i+2) - offset v (i+1)) = 0) : Dyadic E := by
  obtain ⟨b,hb⟩ := (zero_iff _).mp h
  let a := v.T.symm (b - offset v i)
  let t := v.T b + offset v (i+2)
  have u : E (false,w.site i a) (true,w.site (i+2) b) := by
    have e : v.T a + offset v i = b := by simp [a]
    simpa only [e] using (show E (false,w.site i a)
      (true,w.site (i+2) (v.T a + offset v i)) from w.up i a (by change i < 4; omega))
  have s : E (false,w.site (i+1) a) (true,w.site (i+3) t) := by
    have e : v.T a + offset v (i+1) = t := by
      unfold a t
      rw [AddEquiv.apply_symm_apply]
      conv => lhs; rw [← hb]
      abel
    simpa only [e] using (show E (false,w.site (i+1) a)
      (true,w.site (i+3) (v.T a + offset v (i+1))) from
        w.up (i+1) a (by change i+1 < 4; omega))
  have r : E (false,w.site (i+2) b) (true,w.site (i+4) t) :=
    w.up (i+2) b (by change i+2 < 4; omega)
  refine cycle w [((false,i+3),t),((true,i+4),t),((false,i+2),b),((true,i+2),b),
      ((false,i),a),((true,i+1),a),((false,i+1),a),((true,i+3),t)]
    3 ?_ ?_ (by decide) rfl
    (.cons (w.east (i+3) t rfl) (.cons (w.symm r) (.cons (w.stay _ _) (.cons (w.symm u)
      (.cons (w.east i a rfl) (.cons (w.symm (w.stay _ _)) (.cons s
      (.cons (w.symm (w.stay _ _)) (.nil _)))))))))
  · simp [Shape.allowed]; omega
  · simp

theorem rectangle (w : Window E .band v) (i : ℕ) (hi : i < 3)
    (h : proj v (offset v i + offset v (i+3)) = 0) : Dyadic E := by
  have h' : proj v (v.T (offset v i) + offset v (i+3)) = 0 := by
    rwa [map_add,invariant,← map_add]
  obtain ⟨a,ha⟩ := (zero_iff _).mp h'
  let b := a + offset v i
  have u : E (false,w.site i a) (true,w.site (i+3) b) := by
    simpa [Shape.dest,Shape.dark,Shape.twist,hi, Nat.not_le.mpr hi,b,offset] using
      w.up i a (by change i < 6;omega)
  have s : E (false,w.site (i+3) b) (true,w.site i a) := by
    have e : v.T b + offset v (i+3) = a := by
      rw [show b = a + offset v i from rfl,map_add,add_assoc,ha]
    unfold offset at e
    simpa [Shape.dest,Shape.dark,Shape.twist,e] using
      (w.up (i+3) b (by change i+3 < 6;omega))
  refine cycle w [((false,i),a),((true,i+3),b),((false,i+3),b),((true,i),a)]
    2 ?_ ?_ (by decide) rfl
    (.cons u (.cons (w.symm (w.stay _ _)) (.cons s (.cons (w.symm (w.stay _ _)) (.nil _)))))
  · simp [Shape.allowed]; omega
  · simp

end SchreierDipole.Affine
