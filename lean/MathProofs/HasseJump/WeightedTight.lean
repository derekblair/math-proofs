import MathProofs.HasseJump.WeightedOptimum

/-! # Tracing all ties through the maximum tables

A locally inferior score cannot occur on any derivation of a retained
row. This holds before root acceptance, without assumptions on the term.
The comparison changes a child derivation but preserves both port banks.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {w : V × V → ℕ} {t l r : Term V K}
  {X Y : Type} {f : X → V} {g : Y → V} {s : Script K X} {u : Script K Y}
  {z a b : Row V K}

theorem Draw.retained (h : Draw xs w t X f s z)
    (best : ∀ y ∈ table xs w t, y.1 = z.1 → y.2 ≤ z.2) : z ∈ table xs w t := by
  obtain ⟨y,m,e,le⟩ := h.dominated
  exact (show y = z from Prod.ext e (le_antisymm (best y m e) le)) ▸ m

theorem Draw.at_value (h : Draw xs w t X f s z) (pass : Sparse.pass z.1.1 = true)
    (eq : z.2 = value xs w t) : z ∈ table xs w t := by
  apply h.retained
  intro y my key
  have py : Sparse.pass y.1.1 = true := by rw [key,pass]
  rw [eq,value]
  exact Finset.le_sup (f := Prod.snd) (mem_filter.mpr ⟨my,py⟩)

theorem Draw.unary_child (h : Draw xs w t X f s z) (v : Term V K) (c : K → K)
    (p : Panel K) (m : liftRow xs t v c p z ∈
      prune ((table xs w t).image (liftRow xs t v c p))) : z ∈ table xs w t := by
  apply h.retained
  intro y my e
  exact (mem_filter.mp m).2 (liftRow xs t v c p y) (mem_image_of_mem (liftRow xs t v c p) my)
    (by simp only [liftRow,e])

theorem Draw.fork_children (hl : Draw xs w l X f s a) (hr : Draw xs w r Y g u b)
    (p q : Panel K) (m : joinRow xs w l r a b p q ∈ table xs w (.fork l r)) :
    a ∈ table xs w l ∧ b ∈ table xs w r := by
  obtain ⟨x,hx,ex,lx⟩ := hl.dominated
  obtain ⟨y,hy,ey,ly⟩ := hr.dominated
  have trial : joinRow xs w l r x y p q ∈
      candidates xs w l r (table xs w l) (table xs w r) :=
    mem_image.mpr ⟨((x,y),p,q),mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_univ _⟩,rfl⟩
  rw [table] at m
  have le := (mem_filter.mp m).2 _ trial (by simp only [joinRow,ex,ey])
  simp only [joinRow,ex,ey] at le
  have ea : x = a := Prod.ext ex (by omega)
  have eb : y = b := Prod.ext ey (by omega)
  exact ⟨ea ▸ hx,eb ▸ hy⟩

end HasseJump.Clique.Verifier.Weighted
