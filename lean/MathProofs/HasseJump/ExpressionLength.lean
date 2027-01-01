import MathProofs.HasseJump.ExpressionCharge

/-! # A quadratic horizon for shortest expressions -/

namespace HasseJump.Clique.Search
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] {d : Bool} {t : Term V K}

/-- The two nonempty subterms of a fork pay for the new node with one
of their two units of slack. A paint loses a colour, a link gains an arc. -/
theorem Shortest.charge (ok : t.Valid) (h : Shortest d t) (live : t.verts.Nonempty) :
    t.nodes + (paletteOf t).card + 1 ≤ 3 * t.verts.card + (pairsOf d t).card := by
  induction t with
  | empty i => simp [verts] at live
  | leaf x i =>
    have one : (paletteOf (Term.leaf x i)).card = 1 := by simp [paletteOf,verts]
    rw [one,nodes,verts,card_singleton]
    omega
  | fork l r il ir =>
    obtain ⟨a,b⟩ := h.children ok
    obtain ⟨p,q⟩ := h.nonempty ok
    have left := il ok.1 a p
    have right := ir ok.2.1 b q
    have sep : Disjoint l.verts r.verts := disjoint_left.mpr fun x hx => ok.2.2 x hx
    have pal := fork_palette l r
    rw [nodes,verts,card_union_of_disjoint sep,fork_pairs d ok]
    omega
  | paint i j t ih =>
    have sh : Shortest d t := by
      intro u c
      exact Nat.le_of_succ_le_succ (h _ (c.paint i j))
    have small := ih ok sh live
    have step := h.paint_lt (t := t) ok
    have e : pairsOf d (paint i j t) = pairsOf d t := rfl
    rw [nodes,verts,e]
    omega
  | link i j t ih =>
    have sh : Shortest d t := by
      intro u c
      exact Nat.le_of_succ_le_succ (h _ (c.link ok.2))
    have small := ih ok.1 sh live
    have step := h.link_lt ok.1
    have e : paletteOf (link i j t) = paletteOf t := rfl
    rw [nodes,verts,e]
    omega

def horizon (n : ℕ) := n*n + 3*n + 1

omit [DecidableEq V] [DecidableEq K] in
private theorem hasColour (t : Term V K) : Nonempty K := by
  induction t with
  | empty i => exact ⟨i⟩
  | leaf _ i => exact ⟨i⟩
  | fork _ _ il _ => exact il
  | paint i _ _ _ => exact ⟨i⟩
  | link i _ _ _ => exact ⟨i⟩

theorem Shortest.bound (ok : t.Valid) (h : Shortest d t) {n : ℕ} (size : t.verts.card ≤ n) :
    t.nodes ≤ horizon n := by
  by_cases live : t.verts.Nonempty
  · have p : (pairsOf d t).card ≤ n*n := by
      unfold pairsOf
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul size size
    have charge := h.charge ok live
    unfold horizon
    omega
  · obtain ⟨i⟩ := hasColour t
    have e := not_nonempty_iff_eq_empty.mp live
    have c : Copy d t (.empty i) := ⟨⟨e.symm,by simp [e]⟩,trivial,by simp [e]⟩
    exact (h _ c).trans (Nat.succ_le_succ (Nat.zero_le _))

theorem compress (d : Bool) (ok : t.Valid) {n : ℕ} (size : t.verts.card ≤ n) :
    ∃ u, Copy d t u ∧ u.nodes ≤ t.nodes ∧ u.nodes ≤ horizon n := by
  obtain ⟨u,h,sh⟩ := shortest_exists d ok
  have back : Copy d u t := by
    refine ⟨⟨h.support.symm,?_⟩,ok,?_⟩
    · rw [h.support]
      exact fun x hx => (h.colors x hx).symm
    · rw [h.support]
      exact fun x hx y hy => (h.arcs x hx y hy).symm
  exact ⟨u,h,sh _ back,sh.bound h.valid (by rw [h.support]; exact size)⟩

end HasseJump.Clique.Search
