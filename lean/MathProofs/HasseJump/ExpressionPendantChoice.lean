import MathProofs.HasseJump.ExpressionFuture

/-! # An untouched vertex at a join on a pendant path

Among positions one and four at least one is untouched. If the join
met both, its two colour classes would force a cross edge of the path
between positions at distance at least two.
-/

namespace HasseJump.Clique.Search.Pendant

theorem choose {α : Type} (G J : α → α → Prop) (v : Fin 5 → α)
    (path : ∀ i j, G (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (sub : ∀ x y, J x y → G x y) (sym : ∀ x y, J x y → J y x)
    (cross : ∀ x y z w, J x y → J z w → (G x z ∧ G y w) ∨ (G x w ∧ G y z))
    (hit : ∃ i : Fin 4, J (v i.castSucc) (v i.succ)) :
    ∃ i : Fin 4, ∃ z : Fin 5, J (v i.castSucc) (v i.succ) ∧
      0 < z.val ∧ z ≠ i.succ ∧ ∀ j : Fin 5, ¬ J (v z) (v j) := by
  have quiet : ∃ z : Fin 5, 0 < z.val ∧ ∀ j : Fin 5, ¬ J (v z) (v j) := by
    by_cases h : ∃ a : Fin 5, J (v 4) (v a)
    · obtain ⟨a,ha⟩ := h
      refine ⟨1,by decide,?_⟩
      intro b hb
      have near := (path 1 b).mp (sub _ _ hb)
      change 1 + 1 = b.val ∨ b.val + 1 = 1 at near
      rcases cross _ _ _ _ ha hb with ⟨edge,_⟩ | ⟨edge,_⟩
      · have bad := (path 4 1).mp edge
        change 4 + 1 = 1 ∨ 1 + 1 = 4 at bad
        omega
      · have bad := (path 4 b).mp edge
        change 4 + 1 = b.val ∨ b.val + 1 = 4 at bad
        omega
    exact ⟨4,by decide,fun j hj => h ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := hit
  obtain ⟨z,pos,off⟩ := quiet
  refine ⟨i,z,hi,pos,?_,off⟩
  intro eq
  apply off i.castSucc
  rw [eq]
  exact sym _ _ hi

end HasseJump.Clique.Search.Pendant
