import MathProofs.HasseJump.CliqueTerm

/-! # A two-colour undirected expression excludes induced four-vertex paths

At a fork the three edges keep the path in one child. At a link,
three missing pairs force all four colours to agree, so every path
edge must already have been present.
-/

namespace HasseJump.Clique.Search.Two

private theorem fills {i j : Fin 2} (ne : i ≠ j) (u v : Fin 2) :
    Term.rect false i j u v ↔ u ≠ v := by
  have all : ∀ i j u v : Fin 2, i ≠ j →
      ((u = i ∧ v = j) ∨ (false = false ∧ u = j ∧ v = i) ↔ u ≠ v) := by decide
  exact all i j u v ne

theorem no_path {V : Type} [DecidableEq V] {t : Term V (Fin 2)} (ok : t.Valid)
    (a b c d : V) (ab : t.edge false a b) (bc : t.edge false b c) (cd : t.edge false c d)
    (ac : ¬ t.edge false a c) (bd : ¬ t.edge false b d) : t.edge false a d := by
  induction t with
  | empty i => exact False.elim ab
  | leaf x i => exact False.elim ab
  | paint i j t ih => exact ih ok ab bc cd ac bd
  | fork l r il ir =>
    rw [Term.edge] at ab bc cd ac bd ⊢
    have sep := ok.2.2
    rcases bc with ⟨hb,hc,e⟩ | ⟨hb,hc,e⟩
    · obtain ⟨ha,_,f⟩ := ab.resolve_right (fun h => sep b hb h.2.1)
      obtain ⟨_,hd,g⟩ := cd.resolve_right (fun h => sep c hc h.1)
      exact .inl ⟨ha,hd,il ok.1 f e g
        (fun h => ac (.inl ⟨ha,hc,h⟩)) (fun h => bd (.inl ⟨hb,hd,h⟩))⟩
    · obtain ⟨ha,_,f⟩ := ab.resolve_left (fun h => sep b h.2.1 hb)
      obtain ⟨_,hd,g⟩ := cd.resolve_left (fun h => sep c h.1 hc)
      exact .inr ⟨ha,hd,ir ok.2.1 f e g
        (fun h => ac (.inr ⟨ha,hc,h⟩)) (fun h => bd (.inr ⟨hb,hd,h⟩))⟩
  | link i j t ih =>
    simp only [Term.edge,fills ok.2] at ab bc cd ac bd ⊢
    by_cases ad : t.color a = t.color d
    · have sameAC : t.color a = t.color c := Classical.byContradiction fun h => ac (.inr h)
      have sameBD : t.color b = t.color d := Classical.byContradiction fun h => bd (.inr h)
      have sameAB := ad.trans sameBD.symm
      have sameBC := sameAB.symm.trans sameAC
      have sameCD := sameAC.symm.trans ad
      exact .inl (ih ok.1 (ab.resolve_right (fun h => h sameAB))
        (bc.resolve_right (fun h => h sameBC)) (cd.resolve_right (fun h => h sameCD))
        (fun h => ac (.inl h)) (fun h => bd (.inl h)))
    · exact .inr ad

end HasseJump.Clique.Search.Two
