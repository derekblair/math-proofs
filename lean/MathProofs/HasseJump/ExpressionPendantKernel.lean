import MathProofs.HasseJump.ExpressionPendantGrid
import MathProofs.HasseJump.ExpressionTwoPath

/-! # Repeated shortening on the original cover matrix

Each step can start from a partial support. This allows different
paths to be shortened in turn and restored in reverse order. No
covers are recomputed on the smaller sets.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Term Finset
open Profiles (target width)
open Slots.Syntax.Compiler (number number_valid)

variable {p : Poset} {n k : ℕ} {A B : Finset (Fin p.code.N)} {d : Bool}

def On (p : Poset) (d : Bool) (k : ℕ) (A : Finset (Fin p.code.N)) :=
  ∃ t : Term (Fin p.code.N) (Fin k), t.verts = A ∧ Fits d (target d p) (fun _ => false) t

theorem on_full (p : Poset) (d : Bool) (k : ℕ) :
    On p d k univ ↔ width d p ≤ k := by
  rw [← (Profiles.original_spec d p).2.1]
  constructor
  · rintro ⟨t,eq,h⟩
    have full (x) : x ∈ t.verts := by rw [eq]; exact mem_univ _
    exact ⟨t,h.valid,full,fun x y => by simpa using (h.arcs x (full x) y (full y)).symm⟩
  rintro ⟨t,h⟩
  exact ⟨t,eq_univ_of_forall h.2.1,h.1,fun x _ y _ => by simp [h.2.2]⟩

theorem Ray.room (q : Ray p n) (long : 4 ≤ n) (stem : ∀ i : Fin 5, q.r i.val ∈ A)
    (possible : On p d k A) : 3 ≤ k := by
  by_contra! few
  obtain ⟨t,eq,h⟩ := possible
  let c := fun j : Fin k => (⟨j.val,by omega⟩ : Fin 2)
  have inj : Function.Injective c := by
    intro a b e
    have h := congrArg Fin.val e
    simp only [c] at h
    exact Fin.ext h
  let v := fun i : Fin 5 => q.r i.val
  have inside (i) : v i ∈ t.verts := by rw [eq]; exact stem i
  have read (i j) : t.edge d (v i) (v j) ↔ target d p (v i) (v j) := by
    simpa using (h.arcs _ (inside i) _ (inside j)).symm
  have path (i j : Fin 5) : (number c t).edge false (v i) (v j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    rw [number_edge_iff inj,← q.stem_path d long i j,tail_adj]
    suffices same : t.edge false (v i) (v j) ↔ target false p (v i) (v j) from same
    cases d
    · exact read i j
    · exact (symmetric_read t _ _).trans (or_congr (read i j) (read j i))
  have bad := Two.no_path (number_valid inj h.valid) (v 0) (v 1) (v 2) (v 3)
    ((path 0 1).mpr (by decide)) ((path 1 2).mpr (by decide)) ((path 2 3).mpr (by decide))
    (fun e => absurd ((path 0 2).mp e) (by decide)) (fun e => absurd ((path 1 3).mp e) (by decide))
  exact absurd ((path 0 3).mp bad) (by decide)

theorem Ray.shorten (q : Ray p n) (long : 4 ≤ n)
    (stem : ∀ i : Fin 5, q.r i.val ∈ A) (rest : q.more ⊆ A) :
    On p d k A ↔ On p d k (A \ q.more) := by
  constructor
  · rintro ⟨t,eq,h⟩
    refine ⟨without q.more t,?_,kept_fits _ h⟩
    ext x
    rw [kept,mem_sdiff,eq]
  intro small
  let s := q.strip d long
  have room := q.room long (fun i => mem_sdiff.mpr ⟨stem i,s.base i⟩) small
  obtain ⟨t,eq,h⟩ := small
  have ready : s.Ready (fun _ => false) t := by
    refine ⟨h,fun i => ?_,fun x m => ?_,by simp⟩
    · rw [eq]
      exact mem_sdiff.mpr ⟨stem i,s.base i⟩
    · rw [eq] at m
      exact (mem_sdiff.mp m).2
  obtain ⟨u,g⟩ := Strip.grow (s := s) (asymmetric d p) (q.repair d long room) ready
  refine ⟨u,?_,g.fits⟩
  ext x
  rw [g.mem,eq,mem_sdiff]
  exact ⟨fun a => a.elim And.left (fun m => rest m),fun m =>
    (Classical.em (x ∈ q.more)).elim Or.inr (fun b => Or.inl ⟨m,b⟩)⟩

inductive Shortens : Finset (Fin p.code.N) → Finset (Fin p.code.N) → Prop
  | done (X) : Shortens X X
  | step {X Y : Finset (Fin p.code.N)} {m : ℕ} (q : Ray p m) (long : 4 ≤ m)
      (stem : ∀ i : Fin 5, q.r i.val ∈ X) (rest : q.more ⊆ X)
      (later : Shortens (X \ q.more) Y) : Shortens X Y

theorem shortens_preserves (steps : Shortens A B) :
    On p d k A ↔ On p d k B := by
  induction steps with
  | done => rfl
  | step q long stem rest _ ih => exact (q.shorten (d := d) long stem rest).trans ih

theorem kernel_iff (steps : Shortens univ B) :
    On p d k B ↔ width d p ≤ k :=
  (shortens_preserves (k := k) (d := d) steps).symm.trans (on_full p d k)

end HasseJump.Clique.Search.Pendant
