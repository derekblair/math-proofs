import HasseBoundedOffer

/-! Erasing a guide preserves the exact choice of a bounded jump.
The guard in each pair of producers is identical. No reconstruction
of a compressed file from its interpretation is necessary. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l : L} {v : File K} {n depth : ℕ}

private theorem fit_step {x y : Jump K L} {g : Guide}
    {ok : readTile P eq l v x.2.2 g = some (x.1,x.2.1)}
    {path : Follows P (some l) (memory v 0) y.1 (memory y.2.1 0) y.2.2.expand}
    (same : x = y) :
    (fitOffer n g x ok).map BoundedOffer.step = acceptJump n y path := by
  subst y
  unfold fitOffer acceptJump
  split <;> rfl

private theorem fallback {a : Option (BoundedOffer P eq l v n)} {b : Option (Stride P l v n)}
    {x : BoundedOffer P eq l v n} {y : Stride P l v n}
    (hit : a.map BoundedOffer.step = b) (miss : x.step = y) :
    (match a with | some r => r | none => x).step =
      (match b with | some r => r | none => y) := by
  subst b y
  cases a <;> rfl

private theorem band_step (P : Program K L) (eq : MatchPC L) (l : L) (v : File K) (n : ℕ) :
    (partialBand P eq l v n).step = horizontal P eq l v n := by
  dsimp only [partialBand]
  split
  · rename_i ha
    dsimp only [horizontal]
    split
    · rename_i b hb
      cases ha.symm.trans hb
    · rfl
  · rename_i a ha
    symm
    dsimp only [horizontal]
    split
    · rename_i b hb
      have same := Option.some.inj (ha.symm.trans hb)
      subst b
      symm
      refine fallback ?_ ?_
      · exact fit_step rfl
      · rfl
    · rename_i hb
      cases ha.symm.trans hb

private theorem rows_step (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n cap : ℕ) :
    (partialRows P eq depth l v n cap).map BoundedOffer.step = shorter P eq depth l v n cap := by
  dsimp only [partialRows]
  split
  · rename_i small
    rw [shorter,ite_eq_left small] <;> rfl
  · rename_i large
    split
    · rename_i ha
      rw [shorter,ite_eq_right large]
      split
      · rfl
      · rename_i b hb
        cases ha.symm.trans hb
    · rename_i a ha
      rw [shorter,ite_eq_right large]
      split
      · rename_i hb
        cases ha.symm.trans hb
      · rename_i b hb
        have same := Option.some.inj (ha.symm.trans hb)
        subst b
        exact fit_step rfl

theorem boundedOffer_step (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (l : L) (v : File K) (n : ℕ) :
    (boundedOffer P eq depth l v n).step = stride P eq depth l v n := by
  dsimp only [boundedOffer,stride]
  refine fallback (fit_step (offer_eq P eq depth l v)) ?_
  rw [offer_eq]
  exact fallback (rows_step P eq depth l v n _) (band_step P eq l v n)

end HasseCounting.Stack.Replay.Batch
