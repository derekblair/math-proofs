import MathProofs.C8StrongClique.Profile

namespace C8Skeleton.MatchFiveGeometry

variable {V : Type*} {G H : SimpleGraph V}

private theorem ambient_cycle (G : SimpleGraph V) (v : Fin 8 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

theorem forced_bridge (strong : StrongEdges G H)
    {a b x y : V} (ex : H.Adj a x) (ey : H.Adj b y)
    (ab : a ≠ b) (ay : a ≠ y) (xb : x ≠ b) (xy : x ≠ y)
    (nab : ¬ G.Adj a b) (nay : ¬ G.Adj a y) (nxb : ¬ G.Adj x b) :
    G.Adj x y := by
  rcases strong ex ey with h | h | h | h | h | h | h | h
  · exact (ab h).elim
  · exact (ay h).elim
  · exact (xb h).elim
  · exact (xy h).elim
  · exact (nab h).elim
  · exact (nay h).elim
  · exact (nxb h).elim
  · exact h

set_option maxHeartbeats 1000000 in
theorem separated_classes_no_two_each (s : Fin 4 ↪ V)
    (bc : G.Adj (s 1) (s 2)) (cd : G.Adj (s 2) (s 3))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (nab : ¬ G.Adj (s 0) (s 1)) {x₁ x₂ y₁ y₂ : V}
    (hx₁ : ∀ i, x₁ ≠ s i) (hx₂ : ∀ i, x₂ ≠ s i)
    (hy₁ : ∀ i, y₁ ≠ s i) (hy₂ : ∀ i, y₂ ≠ s i)
    (xx : x₁ ≠ x₂) (yy : y₁ ≠ y₂)
    (xb₁ : ¬ G.Adj x₁ (s 1)) (xb₂ : ¬ G.Adj x₂ (s 1))
    (ay₁ : ¬ G.Adj (s 0) y₁) (ay₂ : ¬ G.Adj (s 0) y₂)
    (ex₁ : H.Adj (s 0) x₁) (ex₂ : H.Adj (s 0) x₂)
    (ey₁ : H.Adj (s 1) y₁) (ey₂ : H.Adj (s 1) y₂)
    (dy₂ : G.Adj (s 3) y₂) : False := by
  have xy₁₁ : x₁ ≠ y₁ := fun e => xb₁ (e ▸ (sub ey₁).symm)
  have xy₁₂ : x₁ ≠ y₂ := fun e => xb₁ (e ▸ (sub ey₂).symm)
  have xy₂₁ : x₂ ≠ y₁ := fun e => xb₂ (e ▸ (sub ey₁).symm)
  have xy₂₂ : x₂ ≠ y₂ := fun e => xb₂ (e ▸ (sub ey₂).symm)
  have ab : s 0 ≠ s 1 := fun e => (by decide : (0 : Fin 4) ≠ 1) (s.injective e)
  have bridge₂₁ := forced_bridge strong ex₂ ey₁ ab (Ne.symm (hy₁ 0)) (hx₂ 1) xy₂₁ nab ay₁ xb₂
  have bridge₁₂ := forced_bridge strong ex₁ ey₂ ab (Ne.symm (hy₂ 0)) (hx₁ 1) xy₁₂ nab ay₂ xb₁
  let v : Fin 8 → V := ![x₁,s 0,x₂,y₁,s 1,s 2,s 3,y₂]
  have vinj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, hx₁, hx₂, hy₁, hy₂, fun i => Ne.symm (hx₁ i), fun i => Ne.symm (hx₂ i),
        fun i => Ne.symm (hy₁ i), fun i => Ne.symm (hy₂ i),
        xx, Ne.symm xx, yy, Ne.symm yy, xy₁₁, Ne.symm xy₁₁, xy₁₂, Ne.symm xy₁₂,
        xy₂₁, Ne.symm xy₂₁, xy₂₂, Ne.symm xy₂₂, s.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v vinj
  intro i
  fin_cases i
  · exact (sub ex₁).symm
  · exact sub ex₂
  · exact bridge₂₁
  · exact (sub ey₁).symm
  · exact bc
  · exact cd
  · exact dy₂
  · exact bridge₁₂.symm

end C8Skeleton.MatchFiveGeometry
