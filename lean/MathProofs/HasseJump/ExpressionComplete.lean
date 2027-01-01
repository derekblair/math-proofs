import MathProofs.HasseJump.ExpressionTable

/-! # Completeness at every key, including the minimum length

Induct on the number of rounds with a node budget. Replacing a child
can change its edges underneath future joins. It preserves all the
information needed by the parent and cannot increase the budget.
-/

namespace HasseJump.Clique.Search
open Term

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]
  {d : Bool} {G : V → V → Prop} [DecidableRel G] {xs : List V} {ks : List K}
  {f : Future K} {t : Term V K}

private theorem extend {u : Term V K} {j : ℕ} (all : ∀ x, x ∈ xs) (labels : ∀ i, i ∈ ks)
    (s : Same t u) (h : Fits d G f u) (size : t.nodes ≤ horizon xs.length)
    (le : u.nodes ≤ t.nodes) (m : u ∈ pool xs ks (bank d G xs ks j)) :
    ∃ w ∈ bank d G xs ks (j+1), Same t w ∧ Fits d G f w ∧ w.nodes ≤ t.nodes := by
  obtain ⟨w,mw,sw,hw,lw⟩ := retain all labels h (le.trans size) m
  exact ⟨w,mw,stamp_eq.mp ((stamp_eq.mpr sw).trans (stamp_eq.mpr s)),hw,lw.trans le⟩

theorem at_round (all : ∀ x, x ∈ xs) (labels : ∀ i, i ∈ ks) (j : ℕ)
    (h : Fits d G f t) (size : t.nodes ≤ horizon xs.length) (room : t.nodes ≤ j) :
    ∃ u ∈ bank d G xs ks j, Same t u ∧ Fits d G f u ∧ u.nodes ≤ t.nodes := by
  induction j generalizing t f with
  | zero => cases t <;> simp [nodes] at room
  | succ j ih =>
    cases t with
    | empty i => exact retain all labels h size (pool_empty (labels i))
    | leaf x i => exact retain all labels h size (pool_leaf (all x) (labels i))
    | paint i k t =>
      rw [nodes] at room size
      obtain ⟨u,m,s,ok,le⟩ := ih (fits_paint.mp h) (by omega) (by omega)
      exact extend all labels (s.paint i k) (fits_paint.mpr ok) size
        (Nat.succ_le_succ le) (pool_paint (labels i) (labels k) m)
    | link i k t =>
      rw [nodes] at room size
      obtain ⟨child,ne⟩ := fits_link.mp h
      obtain ⟨u,m,s,ok,le⟩ := ih child (by omega) (by omega)
      exact extend all labels (s.link i k) (fits_link.mpr ⟨ok,ne⟩) size
        (Nat.succ_le_succ le) (pool_link (labels i) (labels k) m)
    | fork l r =>
      rw [nodes] at room size
      obtain ⟨a,ma,sa,ha,la⟩ := ih h.left (by omega) (by omega)
      obtain ⟨b,mb,sb,hb,lb⟩ := ih h.right (by omega) (by omega)
      exact extend all labels (sa.fork sb) (h.replace sa sb ha hb) size
        (Nat.succ_le_succ (Nat.add_le_add la lb)) (pool_fork ma mb)

theorem complete (all : ∀ x, x ∈ xs) (labels : ∀ i, i ∈ ks) (h : Fits d G f t) :
    ∃ u ∈ bank d G xs ks (horizon xs.length), Same t u ∧ Fits d G f u ∧ u.nodes ≤ t.nodes := by
  have size : t.verts.card ≤ xs.length := by
    have sub : t.verts ⊆ xs.toFinset := fun x _ => List.mem_toFinset.mpr (all x)
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le xs)
  obtain ⟨v,c,le,p⟩ := compress d h.valid size
  obtain ⟨u,m,s,ok,q⟩ := at_round all labels _ (h.copy c) p p
  exact ⟨u,m,stamp_eq.mp ((stamp_eq.mpr s).trans (stamp_eq.mpr c.toSame)),ok,q.trans le⟩

end HasseJump.Clique.Search
