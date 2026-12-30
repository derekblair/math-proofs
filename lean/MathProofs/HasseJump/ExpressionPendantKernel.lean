import MathProofs.HasseJump.ExpressionPendantGrid

/-! # Repeated shortening on the original cover matrix

Each step can start from a partial support. This allows different
paths to be shortened in turn and restored in reverse order. No
covers are recomputed on the smaller sets.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Term Finset
open Profiles (target width)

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

theorem Ray.shorten (q : Ray p n) (long : 4 ≤ n) (room : 3 ≤ k)
    (stem : ∀ i : Fin 5, q.r i.val ∈ A) (rest : q.more ⊆ A) :
    On p d k A ↔ On p d k (A \ q.more) := by
  constructor
  · rintro ⟨t,eq,h⟩
    refine ⟨without q.more t,?_,kept_fits _ h⟩
    ext x
    rw [kept,mem_sdiff,eq]
  rintro ⟨t,eq,h⟩
  let s := q.strip d long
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

inductive Shortens (p : Poset) : Finset (Fin p.code.N) → Finset (Fin p.code.N) → Prop
  | done (A) : Shortens p A A
  | step {A B : Finset (Fin p.code.N)} {n : ℕ} (q : Ray p n) (long : 4 ≤ n)
      (stem : ∀ i : Fin 5, q.r i.val ∈ A) (rest : q.more ⊆ A)
      (later : Shortens p (A \ q.more) B) : Shortens p A B

theorem Shortens.preserves (steps : Shortens p A B) (room : 3 ≤ k) :
    On p d k A ↔ On p d k B := by
  induction steps with
  | done => rfl
  | step q long stem rest _ ih => exact (q.shorten (d := d) long room stem rest).trans ih

theorem kernel_iff (steps : Shortens p univ B) (room : 3 ≤ k) :
    On p d k B ↔ width d p ≤ k :=
  (steps.preserves room).symm.trans (on_full p d k)

end HasseJump.Clique.Search.Pendant
