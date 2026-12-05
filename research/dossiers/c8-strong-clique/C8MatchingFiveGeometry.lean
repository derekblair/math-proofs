import C8MatchingBound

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
theorem path_forbids_two_spokes (s : Fin 6 ↪ V)
    (path : ∀ i : Fin 5, G.Adj (s i.castSucc) (s i.succ))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (nab : ¬ G.Adj (s 0) (s 5)) {x y : V}
    (hx : ∀ i, x ≠ s i) (hy : ∀ i, y ≠ s i)
    (nxb : ¬ G.Adj x (s 5)) (nay : ¬ G.Adj (s 0) y)
    (ex : H.Adj (s 0) x) (ey : H.Adj (s 5) y) : False := by
  have xy : x ≠ y := fun e => nxb (e ▸ (sub ey).symm)
  have ab : s 0 ≠ s 5 := fun e => (by decide : (0 : Fin 6) ≠ 5) (s.injective e)
  have bridge := forced_bridge strong ex ey ab (Ne.symm (hy 0)) (hx 5) xy nab nay nxb
  let v : Fin 8 → V := ![s 0,s 1,s 2,s 3,s 4,s 5,y,x]
  have vinj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, hx, hy, fun i => Ne.symm (hx i), fun i => Ne.symm (hy i), xy, Ne.symm xy,
        s.injective.eq_iff] at e ⊢
  apply free
  apply ambient_cycle G v vinj
  intro i
  fin_cases i
  · exact path 0
  · exact path 1
  · exact path 2
  · exact path 3
  · exact path 4
  · exact sub ey
  · exact bridge.symm
  · exact (sub ex).symm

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

theorem path_one_row_empty (s : Fin 6 ↪ V)
    (path : ∀ i : Fin 5, G.Adj (s i.castSucc) (s i.succ))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (nab : ¬ G.Adj (s 0) (s 5)) (outside : V → Prop)
    (off : ∀ x, outside x → ∀ i, x ≠ s i)
    (left : ∀ x, outside x → H.Adj (s 0) x → ¬ G.Adj x (s 5))
    (right : ∀ y, outside y → H.Adj (s 5) y → ¬ G.Adj (s 0) y) :
    (∀ x, outside x → ¬ H.Adj (s 0) x) ∨
      (∀ y, outside y → ¬ H.Adj (s 5) y) := by
  classical
  by_cases h : ∃ x, outside x ∧ H.Adj (s 0) x
  · right
    obtain ⟨x,hx,ex⟩ := h
    intro y hy ey
    exact path_forbids_two_spokes s path sub strong free nab
      (off x hx) (off y hy) (left x hx ex) (right y hy ey) ex ey
  · left
    exact fun x hx ex => h ⟨x,hx,ex⟩

#print axioms path_one_row_empty
#print axioms forced_bridge
#print axioms path_forbids_two_spokes
#print axioms separated_classes_no_two_each
end C8Skeleton.MatchFiveGeometry
