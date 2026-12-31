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
  · rename_i x hx
    symm
    dsimp only [horizontal]
    split
    · rename_i s hs
      have same := Option.some.inj (hx.symm.trans hs)
      subst s
      split
      · rename_i a ha
        obtain ⟨path, ha⟩ : ∃ path, acceptJump n (x.1, x.2.1, ⟨[x.2.2], 1⟩) path = some a := ⟨_, ha⟩
        split
        · rename_i y hy
          obtain ⟨ok, hy⟩ : ∃ ok, fitOffer n Guide.flat (x.1, x.2.1, ⟨[x.2.2], 1⟩) ok = some y := ⟨_, hy⟩
          have hit := fit_step (P := P) (eq := eq) (l := l) (v := v) (n := n) (g := Guide.flat) (ok := ok)
            (path := path) (x := (x.1, x.2.1, ⟨[x.2.2], 1⟩)) rfl
          rw [hy, Option.map_some, ha] at hit
          exact (Option.some.inj hit).symm
        · rename_i hy
          obtain ⟨ok, hy⟩ : ∃ ok, fitOffer n Guide.flat (x.1, x.2.1, ⟨[x.2.2], 1⟩) ok = none := ⟨_, hy⟩
          have hit := fit_step (P := P) (eq := eq) (l := l) (v := v) (n := n) (g := Guide.flat) (ok := ok)
            (path := path) (x := (x.1, x.2.1, ⟨[x.2.2], 1⟩)) rfl
          rw [hy, Option.map_none, ha] at hit
          cases hit
      · rename_i ha
        obtain ⟨path, ha⟩ : ∃ path, acceptJump n (x.1, x.2.1, ⟨[x.2.2], 1⟩) path = none := ⟨_, ha⟩
        split
        · rename_i y hy
          obtain ⟨ok, hy⟩ : ∃ ok, fitOffer n Guide.flat (x.1, x.2.1, ⟨[x.2.2], 1⟩) ok = some y := ⟨_, hy⟩
          have hit := fit_step (P := P) (eq := eq) (l := l) (v := v) (n := n) (g := Guide.flat) (ok := ok)
            (path := path) (x := (x.1, x.2.1, ⟨[x.2.2], 1⟩)) rfl
          rw [hy, Option.map_some, ha] at hit
          cases hit
        · rename_i hy
          rfl
    · rename_i hb
      cases hx.symm.trans hb

private theorem rows_step (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (n cap : ℕ) :
    (partialRows P eq depth l v n cap).map BoundedOffer.step = shorter P eq depth l v n cap := by
  dsimp only [partialRows]
  split
  · rename_i small
    rw [shorter,ite_eq_left small]; rfl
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
  have hit : (fitOffer n (offer P eq depth l v).1 (offer P eq depth l v).2
      (offer_read P eq depth l v)).map BoundedOffer.step =
      acceptJump n (advance P eq depth l v) (advance_ok P eq depth l v).1 :=
    fit_step (offer_eq P eq depth l v)
  split
  · rename_i y hy
    rw [hy, Option.map_some] at hit
    rw [← hit]
  · rename_i hy
    rw [hy, Option.map_none] at hit
    rw [← hit]
    have hit2 := rows_step P eq depth l v n
      ((n+1) / ((offer P eq depth l v).2.2.2.ticks / (offer P eq depth l v).2.2.2.count))
    have cap : (n+1) / ((advance P eq depth l v).2.2.ticks / (advance P eq depth l v).2.2.count) =
        (n+1) / ((offer P eq depth l v).2.2.2.ticks / (offer P eq depth l v).2.2.2.count) := by
      rw [offer_eq]
    rw [cap]
    split
    · rename_i y hy2
      rw [hy2, Option.map_some] at hit2
      rw [← hit2]
    · rename_i hy2
      rw [hy2, Option.map_none] at hit2
      rw [← hit2]
      exact band_step P eq l v n

end HasseCounting.Stack.Replay.Batch
