import MathProofs.DyadicRank.StoredPassCode

/-! A single sweep can read each destination just before replacing
it. Other inputs must be outside the destination set. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

variable {w : ℕ} {h : Store}

theorem paint {ι : Type} {xs : List ι} (dst : ι → Site) (value : ι → ℕ)
    (body : ι → Code Unit) (events : ι → List Action)
    (hd : (xs.map dst).Nodup)
    (step : ∀ i ∈ xs, ∀ u : Store,
      (∀ s, s ∉ xs.map dst ∨ s = dst i → u s = h s) →
      Steps w (body i) u () (Function.update u (dst i) (value i)) (events i)) :
    ∃ g, Steps w (loop body xs) h () g (xs.flatMap events) ∧
      (∀ i ∈ xs, g (dst i) = value i) ∧ (∀ s ∉ xs.map dst, g s = h s) := by
  induction xs generalizing h with
  | nil => exact ⟨h,.stop,by simp,by simp⟩
  | cons i xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    have hi := step i List.mem_cons_self h (fun _ _ => rfl)
    let u := Function.update h (dst i) (value i)
    have ne (j) (hj : j ∈ xs) : dst j ≠ dst i := by
      intro e
      exact hd.1 (List.mem_map.mpr ⟨j,hj,e⟩)
    have next (j) (hj : j ∈ xs) (v : Store)
        (hv : ∀ s, s ∉ xs.map dst ∨ s = dst j → v s = u s) :
        Steps w (body j) v () (Function.update v (dst j) (value j)) (events j) := by
      apply step j (List.mem_cons_of_mem _ hj)
      intro s hs
      rcases hs with hs | rfl
      · rw [List.map_cons,List.mem_cons,not_or] at hs
        exact (hv _ (.inl hs.2)).trans (Function.update_of_ne hs.1 ..)
      · exact (hv _ (.inr rfl)).trans (Function.update_of_ne (ne j hj) ..)
    obtain ⟨g,hg,hv,hp⟩ := ih hd.2 next
    refine ⟨g,?_,?_,?_⟩
    · rw [loop,List.flatMap_cons]
      exact hi.thenDo (f := fun _ => loop body xs) hg
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (hp _ hd.1).trans (Function.update_self ..)
      · exact hv j hj
    · intro s hs
      rw [List.map_cons,List.mem_cons,not_or] at hs
      exact (hp _ hs.2).trans (Function.update_of_ne hs.1 ..)

theorem sweep {n : ℕ} (dst : ℕ → Site) (value : ℕ → ℕ)
    (body : ℕ → Code Unit) (events : ℕ → List Action)
    (hd : Function.Injective dst)
    (step : ∀ i < n, ∀ u : Store,
      (∀ s, (∀ j < n, s ≠ dst j) ∨ s = dst i → u s = h s) →
      Steps w (body i) u () (Function.update u (dst i) (value i)) (events i)) :
    ∃ g, Steps w (loop body (List.range n)) h () g ((List.range n).flatMap events) ∧
      (∀ i < n, g (dst i) = value i) ∧
      (∀ s, (∀ j < n, s ≠ dst j) → g s = h s) := by
  have outside (s) (hn : ∀ j < n, s ≠ dst j) : s ∉ (List.range n).map dst := by
    intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    exact hn j (List.mem_range.mp hj) e.symm
  obtain ⟨g,hg,hv,hp⟩ := paint (h := h) (w := w) dst value body events
    (List.nodup_range.map hd) (xs := List.range n)
    (fun i hi u he => step i (List.mem_range.mp hi) u
      (fun s hs => he s (hs.imp_left (outside s))))
  exact ⟨g,hg,fun i hi => hv i (List.mem_range.mpr hi), fun s hn => hp s (outside s hn)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
