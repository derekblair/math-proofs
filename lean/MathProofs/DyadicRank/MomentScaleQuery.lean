import MathProofs.DyadicRank.MomentScaleLeaf

/-! Compare the two field budgets with their values at rank one.
Preserve the arity of every branch of the signed recurrence. -/
noncomputable section
namespace DyadicRank.MomentGrid
open WordSieve (leafSum)
variable {r p : ℕ}

theorem leafSum_scale (p t : ℕ) (f g : ℕ → ℕ) (h : ∀ j ≤ p, f j ≤ t * g j) :
    leafSum p f ≤ t * leafSum p g := by
  induction p generalizing f g with
  | zero => simpa only [leafSum] using h 0 le_rfl
  | succ p ih =>
    have ha := ih (fun j => f (j+1)) (fun j => g (j+1))
      (fun j hj => h _ (Nat.succ_le_succ hj))
    have hb := ih f g (fun j hj => h j (by omega))
    simp only [leafSum]
    exact (Nat.add_le_add ha (Nat.mul_le_mul_left p hb)).trans_eq (by ring)

theorem branches_scale (n d B α : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    branches n d B α r p ≤ rankScale r p * branches n d B α 1 p := by
  unfold branches
  exact leafSum_scale _ _ _ _ (fun j hj => leafBound_scale n d B α 1 j hr hp hj)

theorem pathsBound_scale (n d b M α m : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    pathsBound n d b M α r m p ≤ rankScale r p * pathsBound n d b M α 1 m p := by
  let B := bits n b
  have h := scale_pos hr hp
  have hu := Nat.le_mul_of_pos_left (setup n B) h
  have hv := Nat.le_mul_of_pos_left ((2+m)*WordSieve.rowColumns n b M) h
  refine (Nat.add_le_add hu (Nat.add_le_add hv
    (leafBound_scale n d B α m m hr hp le_rfl))).trans_eq ?_
  dsimp only [pathsBound,B]
  ring

theorem injectBound_scale (n d b M α : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    injectBound n d b M α r p ≤ rankScale r p * injectBound n d b M α 1 p := by
  let B := bits n b
  have h := scale_pos hr hp
  have hu := Nat.le_mul_of_pos_left (setup n B) h
  have hv := Nat.le_mul_of_pos_left (WordSieve.columns b n M p) h
  have hw := Nat.le_mul_of_pos_left (3*Sieve.overheadCost n p*(b+α+1)) h
  refine (Nat.add_le_add (Nat.add_le_add hu (Nat.add_le_add hv
    (branches_scale n d B α hr hp))) hw).trans_eq ?_
  dsimp only [injectBound,B]
  ring

end DyadicRank.MomentGrid
