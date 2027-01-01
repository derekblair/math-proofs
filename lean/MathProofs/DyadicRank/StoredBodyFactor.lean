import MathProofs.DyadicRank.StoredBodyMarks

/-! A bucket sum starts from its copy. An active row reduces the block
sum. A vacant row contributes the multiplicative identity. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk
variable {p n : ℕ} (q : ℕ) (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n)
  (a : Fin n) {u : List ℕ}

theorem ends_eval (u : List ℕ) (t : Pair n) :
    eval combineJet (markedLoad q z j a u) (endpoints t) =
      castJet q (eval Jet.op (load (mark z j)) (ends p t)) := by
  have h₀ := endpoint_mark q z j a t.1 u (StoredWalk.left p) (by simp [StoredWalk.left])
  have h₁ := endpoint_mark q z j a t.2.1 u (StoredWalk.right p) (by simp [StoredWalk.right])
  simp only [StoredWalk.left] at h₀
  simp only [StoredWalk.right] at h₁
  simp only [endpoints,ends,eval,h₀,h₁,load_site,cast_op]

theorem factor_open (hu : u.length = p) (i : Fin p) (hi : i.val < opened u)
    (zs : List (Fin n)) :
    eval combineJet (markedLoad q z j a u) (factor a zs i) =
      castJet q (eval Jet.op (load (mark z j)) (choices zs (fiber p u i.val))) := by
  rw [choice_eval]
  unfold factor
  induction zs with
  | nil =>
    rw [chain,eval,Jet.sum,markedLoad,load_copy a u _ _ (by omega),ite_eq_left (by omega)]
  | cons x zs ih =>
    rw [chain,eval,eval,middle_mark q z j a x hu i hi,ih,cast_op,Jet.sum]
    rfl

theorem factor_shut (i : Fin p) (hi : opened u ≤ i.val) (zs : List (Fin n)) :
    eval combineJet (markedLoad q z j a u) (factor a zs i) = castJet q Jet.one := by
  unfold factor
  induction zs with
  | nil => rw [chain,eval,markedLoad,load_copy a u _ _ (by omega),ite_eq_right (by omega)]
  | cons x zs ih =>
    have hx : markedLoad q z j a u (loc n (i.val+2) x.val) = castJet q Jet.zero :=
      load_unused a u _ _ (by omega) (by omega) x
    rw [chain,eval,eval,hx,ih,cast_op]
    simp [Jet.op,Jet.plus,Jet.zero,Jet.one]

end DyadicRank.StoredBody
