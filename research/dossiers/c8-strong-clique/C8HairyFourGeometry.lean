import C8HairyFive

namespace Hairy4Rigid
open C8Skeleton

variable {V : Type*} {G H : SimpleGraph V}

/-- With four core vertices, label any two distinct indices as 0 and 1. -/
theorem relabel (i j : Fin 4) (h : i ≠ j) :
    ∃ p : Fin 4 ≃ Fin 4, p 0 = i ∧ p 1 = j := by
  let a := Equiv.swap (0 : Fin 4) i
  let k := a.symm j
  have ha : a 0 = i := Equiv.swap_apply_left 0 i
  have hk : k ≠ 0 := by
    intro hh
    have hj : j = a 0 := by change a.symm j = 0 at hh; simpa using congrArg a hh
    exact h (ha.symm.trans hj.symm)
  refine ⟨(Equiv.swap 1 k).trans a, ?_, ?_⟩
  · change a (Equiv.swap 1 k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk.symm, ha]
  · change a (Equiv.swap 1 k 1) = j
    rw [Equiv.swap_apply_left]
    exact a.apply_symm_apply j

def Off (c l : Fin 4 ↪ V) (x : V) : Prop :=
  (∀ i, x ≠ c i) ∧ (∀ i, x ≠ l i)

theorem petal_hits (c l : Fin 4 ↪ V) (sep : ∀ i j, c i ≠ l j)
    (spoke : ∀ i, H.Adj (c i) (l i))
    (noCross : ∀ i j, i ≠ j → ¬ G.Adj (l i) (c j))
    (noLeaves : ∀ i j, ¬ G.Adj (l i) (l j)) (strong : StrongEdges G H)
    {x : V} (ox : Off c l x) {i j : Fin 4} (ij : i ≠ j) (hx : H.Adj (l i) x) :
    G.Adj x (c j) ∨ G.Adj x (l j) := by
  rcases strong hx (spoke j) with h | h | h | h | h | h | h | h
  · exact ((sep j i).symm h).elim
  · exact (ij (l.injective h)).elim
  · exact (ox.1 j h).elim
  · exact (ox.2 j h).elim
  · exact (noCross i j ij h).elim
  · exact (noLeaves i j h).elim
  · exact Or.inl h
  · exact Or.inr h

set_option maxHeartbeats 1800000 in
/-- Given three distinct petals at leaf i, none of them can see another
support leaf. The obstruction uses two different embedded eight-cycles. -/
theorem three_petals_no_cross (c l : Fin 4 ↪ V)
    (sep : ∀ i j, c i ≠ l j) (sub : H ≤ G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (spoke : ∀ i, H.Adj (c i) (l i))
    (noCross : ∀ i j, i ≠ j → ¬ G.Adj (l i) (c j))
    (noLeaves : ∀ i j, ¬ G.Adj (l i) (l j)) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    {i j : Fin 4} (ij : i ≠ j) {x y z : V}
    (ox : Off c l x) (oy : Off c l y) (oz : Off c l z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : H.Adj (l i) x) (hy : H.Adj (l i) y) (hz : H.Adj (l i) z) :
    ¬ G.Adj x (l j) := by
  intro xj
  have veto (u : V) (ou : Off c l u) (xu : x ≠ u) (hu : H.Adj (l i) u)
      (r : Fin 4) (jr : j ≠ r) : ¬ G.Adj u (c r) := by
    intro ur
    obtain ⟨p,p0,p1⟩ := relabel j r jr
    let v : Fin 8 → V := ![l i, x, l j, c (p 0), c (p 2), c (p 3), c (p 1), u]
    have vinj : Function.Injective v := by
      intro a b e
      fin_cases a <;> fin_cases b <;>
        simp [v, xu, xu.symm, ox.1, ox.2, ou.1, ou.2,
          fun a => (ox.1 a).symm, fun a => (ox.2 a).symm,
          fun a => (ou.1 a).symm, fun a => (ou.2 a).symm,
          sep, fun a b => (sep a b).symm, c.injective.eq_iff,
          l.injective.eq_iff, p.injective.eq_iff, ij, ij.symm] at e ⊢
    have pc (a b : Fin 4) (ab : a ≠ b) :=
      clique (p a) (p b) (fun e => ab (p.injective e))
    apply free
    apply Hairy5Rigid.ambient_cycle G v vinj
    intro k
    fin_cases k
    · exact sub hx
    · exact xj
    · simpa [v,p0] using (sub (spoke j)).symm
    · exact pc 0 2 (by decide)
    · exact pc 2 3 (by decide)
    · exact pc 3 1 (by decide)
    · simpa [v,p1] using ur.symm
    · exact (sub hu).symm
  obtain ⟨p,p0,p1⟩ := relabel i j ij
  have pneq (a b : Fin 4) (ab : a ≠ b) : p a ≠ p b := fun e => ab (p.injective e)
  have n0 (a : Fin 4) (a0 : a ≠ 0) : i ≠ p a := by
    rw [← p0]
    exact pneq _ _ a0.symm
  have n1 (a : Fin 4) (a1 : a ≠ 1) : j ≠ p a := by
    rw [← p1]
    exact pneq _ _ a1.symm
  have hyl : G.Adj y (l (p 2)) :=
    (petal_hits c l sep spoke noCross noLeaves strong oy (n0 2 (by decide)) hy).resolve_left
      (veto y oy xy hy (p 2) (n1 2 (by decide)))
  have hzl : G.Adj z (l (p 3)) :=
    (petal_hits c l sep spoke noCross noLeaves strong oz (n0 3 (by decide)) hz).resolve_left
      (veto z oz xz hz (p 3) (n1 3 (by decide)))
  let v : Fin 8 → V := ![y, l (p 2), c (p 2), c (p 1), c (p 3), l (p 3), z, l (p 0)]
  have vinj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v, yz, yz.symm, oy.1, oy.2, oz.1, oz.2,
        fun a => (oy.1 a).symm, fun a => (oy.2 a).symm,
        fun a => (oz.1 a).symm, fun a => (oz.2 a).symm,
        sep, fun a b => (sep a b).symm, c.injective.eq_iff,
        l.injective.eq_iff, p.injective.eq_iff] at e ⊢
  apply free
  apply Hairy5Rigid.ambient_cycle G v vinj
  intro k
  fin_cases k
  · exact hyl
  · exact (sub (spoke (p 2))).symm
  · exact clique _ _ (pneq 2 1 (by decide))
  · exact clique _ _ (pneq 1 3 (by decide))
  · exact sub (spoke (p 3))
  · exact hzl.symm
  · simpa [v,p0] using (sub hz).symm
  · simpa [v,p0] using sub hy

#print axioms three_petals_no_cross
end Hairy4Rigid
