import MathProofs.HasseJump.WeightedTable
import MathProofs.HasseJump.WeightedInvariant

/-! # Optimality of pruning at every operation -/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset HasseTreedepth

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {w : V × V → ℕ} {t : Term V K}

private theorem unary_best {a b : Row V K} {s : Finset (Row V K)}
    (m : b ∈ s) (e : b.1 = a.1) (le : a.2 ≤ b.2)
    (xs : List V) (t u : Term V K) (f : K → K) (p : Panel K) :
    ∃ z ∈ prune (s.image (liftRow xs t u f p)),
      z.1 = (liftRow xs t u f p a).1 ∧ (liftRow xs t u f p a).2 ≤ z.2 := by
  obtain ⟨z,hz,eq,hi⟩ := prune_best (mem_image_of_mem (liftRow xs t u f p) m)
  exact ⟨z,hz,eq.trans (by simp only [liftRow,e]),le.trans hi⟩

private theorem fork_best {a b x y : Row V K} {s u : Finset (Row V K)}
    (mx : x ∈ s) (ex : x.1 = a.1) (hx : a.2 ≤ x.2)
    (my : y ∈ u) (ey : y.1 = b.1) (hy : b.2 ≤ y.2)
    (xs : List V) (w : V × V → ℕ) (l r : Term V K) (p q : Panel K) :
    ∃ z ∈ prune (candidates xs w l r s u),
      z.1 = (joinRow xs w l r a b p q).1 ∧ (joinRow xs w l r a b p q).2 ≤ z.2 := by
  have m : joinRow xs w l r x y p q ∈ candidates xs w l r s u :=
    mem_image.mpr ⟨((x,y),p,q),mem_product.mpr ⟨mem_product.mpr ⟨mx,my⟩,mem_univ _⟩,rfl⟩
  obtain ⟨z,hz,eq,hi⟩ := prune_best m
  refine ⟨z,hz,eq.trans (by simp only [joinRow,ex,ey]),le_trans ?_ hi⟩
  simp only [joinRow,ex,ey]
  exact Nat.add_le_add_right (Nat.add_le_add hx hy) _

theorem Draw.dominated {X : Type} {f : X → V} {s : Script K X} {z : Row V K}
    (h : Draw xs w t X f s z) :
    ∃ u ∈ table xs w t, u.1 = z.1 ∧ z.2 ≤ u.2 := by
  induction h with
  | empty i => exact ⟨_,mem_singleton_self _,rfl,le_rfl⟩
  | leaf v i a b =>
    rw [table]
    exact ⟨single xs v i a b,mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩,rfl,le_rfl⟩
  | @paint t _ _ _ a i j _ ih =>
    obtain ⟨z,hz,e,le⟩ := ih
    rw [table]
    exact unary_best (a := a) hz e le xs t (.paint i j t) (recode i j) (fun _ _ => false)
  | @link t _ _ _ a i j _ ih =>
    obtain ⟨z,hz,e,le⟩ := ih
    rw [table]
    exact unary_best (a := a) hz e le xs t (.link i j t) id (fun u v => decide (u = i ∧ v = j))
  | @fork l r _ _ _ _ _ _ x y p q _ _ il ir =>
    obtain ⟨a,ha,ea,la⟩ := il
    obtain ⟨b,hb,eb,lb⟩ := ir
    rw [table]
    exact fork_best (a := x) (b := y) ha ea la hb eb lb xs w l r p q

def value (xs : List V) (w : V × V → ℕ) (t : Term V K) : ℕ :=
  ((table xs w t).filter fun z => Sparse.pass z.1.1).sup Prod.snd

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {D : V → V → Prop}

theorem value_eq (w : V × V → ℕ) (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) :
    value xs w t = maxSel w (coversB lt) := by
  unfold value
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro z hz
    obtain ⟨m,pass⟩ := mem_filter.mp hz
    obtain ⟨X,f,s,h⟩ := table_sound m
    obtain ⟨S,ok,eq⟩ := h.accepted all term reach pass
    obtain ⟨a,ha⟩ := ok.2.2.2
    exact eq.le.trans (le_maxSel w (lam := a) ⟨ok.1,ok.2.1,ok.2.2.1,ha⟩)
  · refine maxSel_le w ?_
    intro S a h
    have ok : Feasible (coversB lt) S := ⟨h.1,h.2.1,h.2.2.1,a,h.2.2.2⟩
    obtain ⟨X,f,s,z,d,pass,eq⟩ := attainable xs w all term reach ok
    obtain ⟨u,m,e,le⟩ := d.dominated
    have test : Sparse.pass u.1.1 = true := by rw [e,pass]
    exact (eq.symm.le.trans le).trans (Finset.le_sup (f := Prod.snd) (mem_filter.mpr ⟨m,test⟩))

end HasseJump.Clique.Verifier.Weighted
