import MathProofs.DyadicRank.StoredPassSave

/-! Link the four header requests to the two in-place sweeps. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code
variable {q w a i j : ℕ} {h : Store} {m v : Array ℕ}

set_option maxHeartbeats 600000 in
theorem commit_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    (hv : Vector a h (cell v)) (hi : i < a) (hx : h (Site.pool i) < 2^w)
    (hj : j < 2^w) (r : ℕ) :
    ∃ g, Steps w (commit q a r i j) h () g (save a r i) ∧
      Square a g (update q a m v i) ∧ Fixed r a h g ∧
      Entry a r g (h (Site.pool i)) ⟨j,normalize q a m v i⟩ := by
  let b := r*(a+1)
  let d := Function.update (Function.update h (idSlot r) (h (Site.pool i))) (record b) j
  have dm : Square a d m := by
    intro k hk
    simpa [d] using hm k hk
  have dv : Vector a d (cell v) := by
    intro k hk
    simpa [d] using hv k hk
  obtain ⟨u,hu,hn,hp⟩ := normal_spec hq hw dm hi b v
  have um : Square a u m := fun k hk => (hp _ (by simp)).trans (dm k hk)
  have uv : Vector a u (cell v) := fun k hk => (hp _ (by simp)).trans (dv k hk)
  obtain ⟨g,hg,gm,gp⟩ := erase_spec hq hw um uv hn
  refine ⟨g,?_,gm,?_,?_⟩
  · change Steps w _ _ _ _ ([rd (Site.pool i),wr (idSlot r),wr (record b),rd (sampleCell i)]
        ++ rowLog a b i ++ gridLog a b)
    rw [List.append_assoc]
    refine .get (.put hx (.put hj (.get ?_)))
    change Steps w (seq _ (normalRow q a b i (d (sampleCell i)))) d () g _
    rw [dv _ hi]
    exact hu.thenDo (f := fun _ => loop (eraseCell q a b) (List.range (a*a))) hg
  · constructor
    · intro k
      rw [gp _ (by simp),hp _ (by simp)]
      simp [d]
    · intro k
      rw [gp _ (by simp),hp _ (by simp)]
      simp [d]
    · intro k hk
      rw [gp _ (by simp),hp _ (by simp)]
      simp [d,hk.ne]
    · intro k hk
      have hkb : k < b := hk
      rw [gp _ (by simp),hp _ (by simp; omega)]
      simp [d,hkb.ne]
  · constructor
    · rw [gp _ (by simp),hp _ (by simp)]
      simp [d]
    · change g (record b) = j
      rw [gp _ (by simp),hp _ (by simp; omega)]
      simp [d]
    · exact fun y hy => (gp _ (by simp)).trans (hn y hy)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
