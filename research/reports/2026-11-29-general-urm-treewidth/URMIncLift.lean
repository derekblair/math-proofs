import URMIncBlocks

namespace URMForestLift.Reduction.Incidence
open Numbering Finset
variable {E U V : Type} [LinearOrder E] [LinearOrder V] [LinearOrder U] [Fintype U]
    {g r h z : Tree E V} {b : Finset V} {w : E → Cut.Score}
    {l d : List (V × Option E)} {a c : Set E} {q : E → V × V}
    {m : ℕ} {P : Fin m → U × U} {S : Fin m → ℕ ×ₗ Bool} {φ : ℚ ↪o ℚ}

def Lifted {p : E → V × V} {A : Set E} (view : Presentation P S p w A)
    (φ : ℚ ↪o ℚ) (b : Finset V) (q : E → V × V) (t : E → Prop) :=
  (∀ i, t (view.name i).val ↔ decision P S i) ∧
  Related (labels b (original V U)) (net P (scaled φ ∘ S) (decision P S) (padded view.slot))
    (net q w t (original V U))

theorem lift_join (tr : Trace w b g l r) (ts : Trace w b h d z)
    (left : On g.ends w a (fun i => i ∈ g.edges))
    (right : On h.ends w c (fun i => i ∈ h.edges))
    (dis : Disjoint a c) (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ b)
    (inside : ∀ i ∈ c, (h.ends i).1 ∈ h.vertices ∧ (h.ends i).2 ∈ h.vertices)
    (lg : ∀ i ∈ a, q i = g.ends i) (rh : ∀ i ∈ c, q i = h.ends i)
    (ok : Preserved w a (fun i => i ∈ g.edges)) (good : Preserved w c (fun i => i ∈ h.edges))
    (view : Presentation P S (splice r z.ends) w (↑r.edges ∪ ↑z.edges))
    (scores : Aligned view φ) (test : ∀ i, (ofLex (S i)).2 = false → decision P S i) :
    ∃ t, On q w (a ∪ c : Set E) t ∧ Preserved w (a ∪ c) t ∧ Lifted view φ b q t ∧
      ∃ s : E → Prop, (∀ i, s (view.name i).val ↔ decision P S i) ∧
        Replays g r a s t ∧ Replays h z c s t := by
  have apart := dis.mono (tr.names_inside left) (ts.names_inside right)
  have lr (i) (hi : i ∈ r.edges) : splice r z.ends i = r.ends i := if_pos hi
  have rz (i) (hi : i ∈ z.edges) : splice r z.ends i = z.ends i :=
    if_neg (fun hit => Set.disjoint_left.mp apart hit hi)
  obtain ⟨s,small,copy,safe⟩ := view.scan
  obtain ⟨t,run,L,R⟩ := tr.inflate_join ts left right dis sep inside lr rz lg rh small
  have checked := (union_preserved ..).mp (safe.mp test)
  refine ⟨t,run,(union_preserved ..).mpr ⟨?_,?_⟩,⟨?_,?_⟩,s,copy,L,R⟩
  · exact (L.safe tr left (fun i => (ofLex (w i)).2 = false) ok).mpr checked.1
  · exact (R.safe ts right (fun i => (ofLex (w i)).2 = false) good).mpr checked.2
  · intro i
    refine Iff.trans ?_ (copy i)
    rcases (view.name i).property with hi|hi
    · exact L.copy tr left _ hi
    · exact R.copy ts right _ hi
  · have full : net q w t (original V U) =
        plus (part g w t (original V U)) (part h w t (original V U)) := by
      apply split_net
      · intro i
        constructor
        · intro hit
          rcases run.sub i hit with hi|hi
          · exact .inl ⟨((L i hi).mp hit).1,hit⟩
          · exact .inr ⟨((R i hi).mp hit).1,hit⟩
        · exact fun e => e.elim And.right And.right
      · exact fun i hi => lg _ (left.sub i hi.1)
      · exact fun i hi => rh _ (right.sub i hi.1)
    rw [present_net view scores small.sub copy,split_scan apart small.sub,full]
    exact (replay_join tr ts left right L R inl_inj sep (off_label inl_inj)).symm

theorem lift_extra (tr : Trace w b g l r)
    (child : On g.ends w a (fun i => i ∈ g.edges))
    (dis : Disjoint a c) (term : ∀ i ∈ c, (q i).1 ∈ b ∧ (q i).2 ∈ b)
    (old : ∀ i ∈ a, q i = g.ends i) (ok : Preserved w a (fun i => i ∈ g.edges))
    (view : Presentation P S (splice r q) w (↑r.edges ∪ c))
    (scores : Aligned view φ) (test : ∀ i, (ofLex (S i)).2 = false → decision P S i) :
    ∃ t, On q w (a ∪ c : Set E) t ∧ Preserved w (a ∪ c) t ∧ Lifted view φ b q t ∧
      ∃ s : E → Prop, (∀ i, s (view.name i).val ↔ decision P S i) ∧
        Replays g r a s t ∧ ∀ i ∈ c, t i ↔ s i := by
  have apart := dis.mono_left (tr.names_inside child)
  have ext (i) (hi : i ∈ c) : splice r q i = q i :=
    if_neg (fun hit => Set.disjoint_left.mp apart hit hi)
  have outside : Exterior g b (fun j : ↥c => q j.val) := by
    intro x _ hx j
    obtain ⟨h₁,h₂⟩ := term _ j.property
    exact ⟨fun eq => hx (eq ▸ h₁),fun eq => hx (eq ▸ h₂)⟩
  obtain ⟨s,small,copy,safe⟩ := view.scan
  obtain ⟨t,run,R,stay⟩ := tr.inflate child dis outside (fun i hi => if_pos hi) old ext small
  have rep : Replays g r a s t := R
  have checked := (union_preserved ..).mp (safe.mp test)
  refine ⟨t,run,(union_preserved ..).mpr ⟨?_,?_⟩,⟨?_,?_⟩,s,copy,rep,stay⟩
  · exact (rep.safe tr child (fun i => (ofLex (w i)).2 = false) ok).mpr checked.1
  · exact fun i hi sel => (stay i hi).mpr (checked.2 i hi sel)
  · intro i
    refine Iff.trans ?_ (copy i)
    rcases (view.name i).property with hi|hi
    · exact rep.copy tr child _ hi
    · exact stay _ hi
  · have same : (fun i => i ∈ c ∧ t i) = (fun i => i ∈ c ∧ s i) :=
      funext fun i => propext (and_congr_right (stay i))
    have under : (↑g.edges : Set E) ⊆ a := fun i hi => child.sub i hi
    rw [present_net view scores small.sub copy,split_scan apart small.sub,
      split_full under run.sub (fun i hi ht => ((R i hi).mp ht).1) old,same,
      ← part_congr (g := r) (w := w) (f := original V U) (rep.copy tr child)]
    apply Related.symm
    refine replay tr inl_inj ?_ (fun x _ => off_label inl_inj x) ?_
    · intro x hx off
      apply free_net
      intro i hi
      obtain ⟨u,v⟩ := outside x hx off ⟨i,hi.1⟩
      exact ⟨fun e => u (Sum.inl.inj e),fun e => v (Sum.inl.inj e)⟩
    · exact fun i hi no => (R _ (child.sub i hi)).mpr ⟨hi,fun hit => (no hit).elim⟩

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.lift_join
#print axioms URMForestLift.Reduction.Incidence.lift_extra
