import MathProofs.CubicGraceful.Mass

/-! Order the vertices so that a row places its new neighbors first
within each class of vertices indistinguishable in the previous rows. -/
namespace CubicGraceful
open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def Ordered (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → G.Adj i k → ¬G.Adj i j →
    ∃ t, t < i ∧ ¬(G.Adj t j ↔ G.Adj t k)

theorem normalize (G : SimpleGraph (Fin n)) :
    ∃ H : SimpleGraph (Fin n), Nonempty (H ≃g G) ∧ Ordered H := by
  classical
  let entry (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
    if G.Adj (p i) (p j) then 1 else 0
  let key (p : Equiv.Perm (Fin n)) : Lex (Fin n → Lex (Fin n → ℕ)) :=
    toLex fun i => toLex (entry p i)
  obtain ⟨p,_,best⟩ := Finset.exists_max_image Finset.univ key Finset.univ_nonempty
  refine ⟨G.comap p,⟨Iso.comap p G⟩,?_⟩
  intro i j k ij jk ik nij
  by_contra! agree
  let q := (Equiv.swap j k).trans p
  have unchanged (v : Fin n) (hv : v < j) : q v = p v := by
    dsimp only [q,Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hv.ne (hv.trans jk).ne]
  have qj : q j = p k := by simp [q]
  have qk : q k = p j := by simp [q]
  have better : key p < key q := by
    refine ⟨i,?_,j,?_,?_⟩
    · intro t ht
      change toLex (entry p t) = toLex (entry q t)
      apply congrArg toLex
      funext v
      unfold entry
      rw [unchanged t (ht.trans ij)]
      have eq : G.Adj (p t) (p j) ↔ G.Adj (p t) (p k) := agree t ht
      by_cases hj : v = j
      · subst v
        simp only [qj,eq]
      by_cases hk : v = k
      · subst v
        simp only [qk,eq]
      have hv : q v = p v := by simp only [q,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hj hk]
      rw [hv]
    · intro v hv
      change entry p i v = entry q i v
      unfold entry
      rw [unchanged i ij, unchanged v hv]
    · change entry p i j < entry q i j
      change G.Adj (p i) (p k) at ik
      change ¬G.Adj (p i) (p j) at nij
      simp [entry,unchanged i ij,qj,ik,nij]
  exact (not_lt_of_ge (best q (Finset.mem_univ q))) better

/-- A proper nonempty prefix cannot have all of its neighbors inside. -/
theorem crosses (hc : G.Connected) (i : Fin n) (pos : 0 < i.val) :
    ∃ u v, u < i ∧ i ≤ v ∧ G.Adj u v := by
  by_contra! closed
  have follows {a b : Fin n} (walk : G.Walk a b) (ha : a < i) : b < i := by
    induction walk with
    | nil => exact ha
    | @cons u v _ adj _ ih =>
      apply ih
      exact lt_of_not_ge (fun h => closed u v ha h adj)
  obtain ⟨path⟩ := hc.preconnected ⟨0,by omega⟩ i
  exact (lt_irrefl i) (follows path pos)

end CubicGraceful
