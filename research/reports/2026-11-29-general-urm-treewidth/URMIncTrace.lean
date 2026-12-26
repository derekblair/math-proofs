import URMIncContract

namespace URMForestLift.Reduction.Incidence
open Finset
variable {E V U W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {f : V → U} {s : E → Prop} {w : E → W}
    {G : Net U W} {B : U → Prop} {b : Finset V} {l : List (V × Option E)}

/-- Run the recorded contractions after a parent scan. Arbitrary
surviving names may have been cut. Every contracted name stays. -/
theorem replay (tr : Trace w b g l r) (inj : Function.Injective f)
    (outside : ∀ x ∈ g.vertices, x ∉ b → Free G (f x))
    (privateV : ∀ x ∈ g.vertices, x ∉ b → ¬ B (f x))
    (keep : ∀ i ∈ g.edges, i ∉ r.edges → s i) :
    Related B (plus (part g w s f) G) (plus (part r w s f) G) := by
  induction tr with
  | stop => exact .refl _ _
  | alone _ _ _ _ ih =>
    exact ih (fun x h => outside x (mem_erase.mp h).2)
      (fun x h => privateV x (mem_erase.mp h).2) keep
  | @step a x y i l r hc hx h pick hi ends tail ih =>
    have cand := mem_filter.mp (show x ∈ candidates a b from hx.symm ▸ min'_mem _ hc)
    obtain ⟨mem,off⟩ := mem_sdiff.mp cand.1
    have sub : r.edges ⊆ a.edges.erase i := (Trace.paths _ _ _ tail).1
    have kept := keep i hi (fun hit => (mem_erase.mp (sub hit)).1 rfl)
    have best (j) (hj : j ∈ incident a x) : w j ≤ w i := by
      rw [pick]
      exact ((strongest_spec a w x h).2 j hj).1
    exact (drop_one inj (outside x mem off) (privateV x mem off)
      hi ends kept cand.2 best).trans
      (ih (fun z hz => outside z (mem_erase.mp hz).2)
        (fun z hz => privateV z (mem_erase.mp hz).2)
        (fun j hj => keep j (mem_erase.mp hj).2))

theorem reduce_net (tr : Trace w b g l r) (inj : Function.Injective f)
    (privateV : ∀ x ∈ g.vertices, x ∉ b → ¬ B (f x)) :
    Related B (whole g w f) (whole r w f) := by
  let zero : Net U W := fun _ _ _ => False
  have eq (a : Tree E V) : plus (part a w (fun _ => True) f) zero = whole a w f := by
    funext u v q
    simp only [plus,part,zero,whole,net,and_true,or_false]
  rw [← eq g,← eq r]
  exact replay tr inj (fun _ _ _ _ _ _ h => h.elim) privateV (fun _ _ _ => trivial)

omit [LinearOrder E] [LinearOrder V] [LinearOrder W] in
theorem part_congr {t : E → Prop} (eq : ∀ i ∈ g.edges, s i ↔ t i) :
    part g w s f = part g w t f := by
  have e : (fun i => i ∈ g.edges ∧ s i) = (fun i => i ∈ g.edges ∧ t i) :=
    funext fun i => propext (and_congr_right (eq i))
  unfold part
  rw [e]

/-- Reduce the very forest picked by inflate_join. No fresh choice of
a maximum spanning forest is permitted on either of the two sides. -/
theorem replay_join {a c : Set E} {h z : Tree E V} {t : E → Prop} {d : List (V × Option E)}
    (tr : Trace w b g l r) (ts : Trace w b h d z)
    (left : On g.ends w a (fun i => i ∈ g.edges))
    (right : On h.ends w c (fun i => i ∈ h.edges))
    (L : Replays g r a s t) (R : Replays h z c s t)
    (inj : Function.Injective f) (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ b)
    (priv : ∀ x, x ∉ b → ¬ B (f x)) :
    Related B (plus (part g w t f) (part h w t f))
      (plus (part r w s f) (part z w s f)) := by
  have one : Related B (plus (part g w t f) (part h w t f))
      (plus (part r w t f) (part h w t f)) := by
    refine replay tr inj ?_ (fun x _ => priv x) ?_
    · intro x hx off
      exact part_free (fun y hy => inj.ne (by rintro rfl; exact off (sep _ hx hy)))
    · intro i hi miss
      exact (L _ (left.sub i hi)).mpr ⟨hi,fun hit => (miss hit).elim⟩
  have two : Related B (plus (part h w t f) (part r w t f))
      (plus (part z w t f) (part r w t f)) := by
    refine replay ts inj ?_ (fun x _ => priv x) ?_
    · intro x hx off
      exact part_free (fun y hy => inj.ne (by rintro rfl; exact off (sep _ (tr.vertices_subset hy) hx)))
    · intro i hi miss
      exact (R _ (right.sub i hi)).mpr ⟨hi,fun hit => (miss hit).elim⟩
  rw [part_congr (g := r) (w := w) (f := f) (L.copy tr left),
    part_congr (g := z) (w := w) (f := f) (R.copy ts right)] at two
  rw [part_congr (g := r) (w := w) (f := f) (L.copy tr left)] at one
  exact one.trans ((Related.plus_comm _ _ _).trans (two.trans (Related.plus_comm _ _ _)))

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.replay
#print axioms URMForestLift.Reduction.Incidence.reduce_net
#print axioms URMForestLift.Reduction.Incidence.part_congr
#print axioms URMForestLift.Reduction.Incidence.replay_join
