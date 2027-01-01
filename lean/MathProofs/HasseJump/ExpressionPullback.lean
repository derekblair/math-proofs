import MathProofs.HasseJump.ExpressionSearch

/-! # Changing the carrier of a named expression

The new vertices map to old vertices. An injection deletes unused names,
a surjection replaces leaves by independent sets. Off-support colours
can change when pruning one side of a fork.
-/

namespace HasseJump.Clique.Search.Profiles
open Term Finset

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [DecidableEq K]
  {f : W → V} {d : Bool} {t l r : Term V K} {u a b : Term W K}

structure Pull (d : Bool) (f : W → V) (t : Term V K) (u : Term W K) : Prop where
  valid : u.Valid
  mem : ∀ x, x ∈ u.verts ↔ f x ∈ t.verts
  color : ∀ x ∈ u.verts, u.color x = t.color (f x)
  edge : ∀ x ∈ u.verts, ∀ y ∈ u.verts, u.edge d x y ↔ t.edge d (f x) (f y)

theorem Pull.presents (h : Pull d f t u) {G : V → V → Prop} {H : W → W → Prop}
    (p : t.Presents d G) (eq : ∀ x y, G (f x) (f y) ↔ H x y) : u.Presents d H := by
  have full (x : W) := (h.mem x).mpr (p.2.1 _)
  exact ⟨h.valid,full,fun x y =>
    (h.edge x (full x) y (full y)).trans ((p.2.2 _ _).trans (eq x y))⟩

theorem Pull.fork (hl : Pull d f l a) (hr : Pull d f r b) (ok : (fork l r).Valid) :
    Pull d f (.fork l r) (.fork a b) := by
  refine ⟨⟨hl.valid,hr.valid,fun x h k =>
    ok.2.2 _ ((hl.mem x).mp h) ((hr.mem x).mp k)⟩,?_,?_,?_⟩
  · intro x
    rw [verts,verts,mem_union,mem_union,hl.mem,hr.mem]
  · intro x hx
    rw [Term.color,Term.color]
    by_cases p : x ∈ a.verts
    · rw [if_pos p,if_pos ((hl.mem x).mp p),hl.color x p]
    · rw [if_neg p,if_neg (mt (hl.mem x).mpr p),hr.color x ((mem_union.mp hx).resolve_left p)]
  · intro x _ y _
    rw [Term.edge,Term.edge]
    have part {v : Term V K} {w : Term W K} (h : Pull d f v w) :
        (x ∈ w.verts ∧ y ∈ w.verts ∧ w.edge d x y) ↔
          (f x ∈ v.verts ∧ f y ∈ v.verts ∧ v.edge d (f x) (f y)) := by
      rw [← h.mem,← h.mem]
      exact and_congr_right fun hx => and_congr_right fun hy => h.edge x hx y hy
    exact or_congr (part hl) (part hr)

theorem Pull.paint (h : Pull d f t u) (i j : K) :
    Pull d f (.paint i j t) (.paint i j u) :=
  ⟨h.valid,h.mem,fun x hx => congrArg (recode i j) (h.color x hx),h.edge⟩

theorem Pull.link (h : Pull d f t u) {i j : K} (ne : i ≠ j) :
    Pull d f (.link i j t) (.link i j u) := by
  refine ⟨⟨h.valid,ne⟩,h.mem,h.color,?_⟩
  intro x hx y hy
  rw [Term.edge,Term.edge,h.edge x hx y hy,h.color x hx,h.color y hy]

omit [DecidableEq K] in
theorem fork_card (ok : (fork l r).Valid) :
    (fork l r).verts.card = l.verts.card + r.verts.card :=
  card_union_of_disjoint (disjoint_left.mpr fun x hx => ok.2.2 x hx)

omit [DecidableEq K] in
theorem leaves_le (t : Term V K) : 2 * t.verts.card ≤ t.nodes + 1 := by
  induction t with
  | empty i => simp [verts]
  | leaf x i => simp [verts,nodes]
  | fork l r il ir =>
    have := card_union_le l.verts r.verts
    rw [verts,nodes]
    omega
  | paint i j t ih => rw [verts,nodes]; omega
  | link i j t ih => rw [verts,nodes]; omega

end HasseJump.Clique.Search.Profiles
