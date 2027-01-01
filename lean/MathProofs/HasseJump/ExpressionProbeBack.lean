import MathProofs.HasseJump.ExpressionProbeMatch

/-! # Backtracking in the original search layers

The choices in a layer are finite. No recomputation of the search
graph after an individual exchange is needed. For a vertex outside
the layer, even the span after removing its representative can only
shrink. This is the no-shortcut property of a shortest path.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

def Arc (S : Finset V) (B : Finset (V × Bool)) (x : V) :=
  ∃ p ∈ owners S, ∃ q ∈ B, q.1 = x ∧ ¬ Spanned G (B.erase q) p

noncomputable def back (W U : Finset V) (B : Finset (V × Bool)) :
    ℕ → V → Finset (V × Bool)
  | 0, _ => B
  | j+1, x => by
    classical
    exact if x ∈ layer G W U B j then back W U B j x
    else if e : Arc G (layer G W U B j) B x then
      insert e.choose ((back W U B j e.choose.1).erase e.choose_spec.2.choose)
    else B

structure Moved (W U : Finset V) (B : Finset (V × Bool)) (S : Finset V) (x : V)
    (C : Finset (V × Bool)) : Prop where
  valid : Matching G W U C
  size : C.card = B.card
  vacancy : Missing C x
  span : ∀ p ∈ C, Spanned G B p
  keep : ∀ q ∈ B, q.1 ∉ S → q ∈ C
  puncture : ∀ q ∈ B, q.1 ∉ W → q.1 ∉ S → ∀ r ∈ C.erase q, Spanned G (B.erase q) r

variable {G} {W U S : Finset V} {B C : Finset (V × Bool)}
  {x : V} {p q : V × Bool} {j : ℕ}

theorem Moved.weaken (h : Moved G W U B S x C) {R : Finset V} (sub : S ⊆ R) :
    Moved G W U B R x C :=
  ⟨h.valid,h.size,h.vacancy,h.span,
    fun a m out => h.keep a m (fun t => out (sub t)),
    fun a m free out => h.puncture a m free (fun t => out (sub t))⟩

theorem advance_path (h : Matching G W U B)
    (prev : Moved G W U B (layer G W U B j) p.1 C)
    (stop : Blocked G (layer G W U B j) B)
    (hp : p ∈ owners (layer G W U B j)) (hq : q ∈ B) (eq : q.1 = x)
    (out : ¬ Spanned G (B.erase q) p) (fresh : x ∉ layer G W U B j)
    (reach : x ∈ layer G W U B (j+1)) :
    Moved G W U B (layer G W U B (j+1)) x (insert p (C.erase q)) := by
  subst x
  have free := layer_sub (mem_product.mp hp).1
  have opt := (mem_sdiff.mp (layer_sub reach)).2
  have new : ¬ Spanned G (C.erase q) p :=
    fun s => out (s.trans (prev.puncture q hq opt fresh))
  obtain ⟨ok,size,miss⟩ := prev.valid.replace (p := p) (q := q) free prev.vacancy (prev.keep q hq fresh) opt new
  refine ⟨ok,size.trans prev.size,miss,?_,?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with e | m
    · subst r
      exact stop p hp
    · exact prev.span r (mem_erase.mp m).2
  · intro a ha outside
    have ne : a ≠ q := fun e => outside (e.symm ▸ reach)
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,prev.keep a ha (fun m => outside (layer_mono m))⟩)
  · intro a ha optional outside r hr
    have earlier : a.1 ∉ layer G W U B j := fun m => outside (layer_mono m)
    obtain ⟨ne,inNew⟩ := mem_erase.mp hr
    rcases mem_insert.mp inNew with e | m
    · subst r
      by_contra bad
      exact outside (step_iff.mpr (.inr ⟨mem_sdiff.mpr ⟨h.inside _ ha,optional⟩,
        p,hp,a,ha,rfl,bad⟩))
    · exact prev.puncture a ha optional earlier r (mem_erase.mpr ⟨ne,(mem_erase.mp m).2⟩)

theorem back_spec (h : Matching G W U B) (reach : x ∈ layer G W U B j)
    (safe : ∀ i < j, Blocked G (layer G W U B i) B) :
    Moved G W U B (layer G W U B j) x (back G W U B j x) := by
  classical
  induction j generalizing x with
  | zero =>
    rw [back]
    exact ⟨h,rfl,(source_iff.mp reach).2,fun _ m => spanned_mem m,fun _ m _ => m,
      fun _ _ _ _ _ m => spanned_mem m⟩
  | succ j ih =>
    have earlier : ∀ i < j, Blocked G (layer G W U B i) B :=
      fun i m => safe i (Nat.lt_succ_of_lt m)
    rw [back]
    by_cases seen : x ∈ layer G W U B j
    · rw [if_pos seen]
      exact (ih seen earlier).weaken layer_mono
    have e : Arc G (layer G W U B j) B x := ((step_iff.mp reach).resolve_left seen).2
    rw [if_neg seen,dif_pos e]
    have first := e.choose_spec.1
    have last := e.choose_spec.2.choose_spec
    exact advance_path (p := e.choose) (q := e.choose_spec.2.choose) h
      (ih (mem_product.mp first).1 earlier)
      (safe j (Nat.lt_succ_self j)) first last.1 last.2.1 last.2.2 seen reach

theorem augment (h : Matching G W U B) (hp : p ∈ owners (layer G W U B j))
    (out : ¬ Spanned G B p) (safe : ∀ i < j, Blocked G (layer G W U B i) B) :
    let C := insert p (back G W U B j p.1)
    Matching G W U C ∧ C.card = B.card + 1 := by
  have hit := (mem_product.mp hp).1
  have moved := back_spec h hit safe
  obtain ⟨ok,size⟩ := moved.valid.add (p := p) (layer_sub hit) moved.vacancy
    (fun m => out (m.trans moved.span))
  exact ⟨ok,size.trans (congrArg Nat.succ moved.size)⟩

end HasseJump.Clique.Search.Probe
