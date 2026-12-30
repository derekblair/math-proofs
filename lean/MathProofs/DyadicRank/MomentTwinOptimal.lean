import MathProofs.DyadicRank.MomentTwinSymmetric

/-! Every row equality attainable by a diagonal change holds for
the single diagonal found by the partner scan. Symmetry then gives
the column assertion without another pass through the input. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Route (Input)
variable {n : ℕ} {N : Input n} {D : Fin n → Bool} {x y : Fin n}

theorem Undirected.forced (h : Undirected N) (hn : ∀ a, a ∉ N a) (hne : x ≠ y)
    (he : (augment N D x).toFinset = (augment N D y).toFinset) :
    mixed N x = D x := by
  have hx := bit_forced hn hne he
  have hy := bit_forced hn hne.symm he.symm
  have hd : D x = true ↔ D y = true := hx.trans ((h y x).trans hy.symm)
  by_cases e : D x = true
  · have f := hd.mp e
    refine Eq.trans ((mixed_iff N x).mpr ⟨y,(h y x).mp (hx.mp e),?_⟩) e.symm
    simpa only [uniform,augment,e,f] using he
  · have f : D y ≠ true := fun ht => e (hd.mpr ht)
    simp only [augment,ite_eq_right e,ite_eq_right f] at he
    have hm := incompatible h hn hne he
    cases hl : mixed N x <;> cases hr : D x
    · rfl
    · exact (e hr).elim
    · exact (hm hl).elim
    · rfl

theorem Undirected.retains (h : Undirected N) (hn : ∀ a, a ∉ N a)
    (he : (augment N D x).toFinset = (augment N D y).toFinset) :
    (augment N (mixed N) x).toFinset = (augment N (mixed N) y).toFinset := by
  by_cases hne : x = y
  · rw [hne]
  simp only [augment,h.forced hn hne he,h.forced hn (Ne.symm hne) he.symm]
  exact he

theorem Undirected.optimal (h : Undirected N) (hn : ∀ a, a ∉ N a)
    {C : Maps n} (hc : C.Valid (augment N D)) :
    (canonical (augment N (mixed N))).volume ≤ C.volume := by
  apply canonical_min (B := augment N (mixed N))
  constructor
  · intro a
    exact h.retains hn (hc.1 a)
  · intro a
    have ha := hc.2 a
    rw [(h.aug D).column,(h.aug D).column] at ha
    rw [(h.aug (mixed N)).column,(h.aug (mixed N)).column]
    exact h.retains hn ha

end DyadicRank.MomentTwin
