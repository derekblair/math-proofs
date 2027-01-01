import MathProofs.DyadicRank.StoredFastLoopResidual
import MathProofs.DyadicRank.StoredFastLoopCover

/-! Correctness of the concrete scan. A row with nonzero residual
cannot have been retired. The unused-name guard thus never rejects
a pivot on distinct labels. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {q n : ℕ} [Fact q.Prime] {xs us : List ℕ} {N : Rows} {t : Shore}
variable {cs : List (List ℕ)} {m : Array ℕ}

theorem transformed (P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q))
    (i : Fin xs.length) (j : Fin n) :
    let A := P * panel (ZMod q) n N t xs
    StoredPivot.update P (fun x => A x j) (fun y => P i y / A i j) *
      panel (ZMod q) n N t xs = residual A i j := by
  let R := fun u : Fin xs.length => supports n N t (xs.get u)
  have hs : StoredPivot.sample R P j =
      fun x => (P * StoredPivot.mat (ZMod q) R) x j :=
    funext (StoredPivot.sample_eq R P j)
  have hu := StoredPivot.update_eq R P i j
  rw [hs] at hu
  exact hu

set_option maxHeartbeats 800000 in
theorem correct (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n)
    (hc : cs ⊆ columns xs.length (keys N t xs))
    {P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)} (hm : Holds m P)
    (hl : Live xs (P * panel (ZMod q) n N t xs) us)
    (hz : Covered (P * panel (ZMod q) n N t xs) cs) :
    Enough xs (P * panel (ZMod q) n N t xs) (scan q xs cs m us).kept := by
  induction cs generalizing m us P with
  | nil => exact zero_enough (fun j => hz j (by simp))
  | cons c cs ih =>
    have h₀ := hc List.mem_cons_self
    have h₁ : cs ⊆ columns xs.length (keys N t xs) :=
      fun _ h => hc (List.mem_cons_of_mem _ h)
    let j : Fin n := ⟨label xs.length c,label_lt ht h₀⟩
    let A := P * panel (ZMod q) n N t xs
    have hv := sample_eq (t := t) hn hm j (column_perm h₀).2
    simp only [scan]
    split
    next hf =>
      have hzero (x : Fin xs.length) : A x j = 0 := by
        have h := List.find?_eq_none.mp hf x.val (List.mem_range.mpr x.isLt)
        simpa [hv x,ZMod.val_eq_zero,A] using h
      exact ih h₁ hm hl (pass_cover hz rfl hzero)
    next k hf =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      let i : Fin xs.length := ⟨k,hk⟩
      have hp : A i j ≠ 0 := by
        have h := List.find?_some hf
        rw [show k = i.val from rfl, hv i] at h
        simpa [ZMod.val_eq_zero,A] using h
      have hget : xs[k]?.getD 0 = xs.get i := by rw [List.getElem?_eq_getElem hk]; rfl
      simp only [hget, hl i j hp, ↓reduceIte]
      apply lift_enough hp
      have hnew := advance hm hv i hp
      have he := transformed (N := N) (t := t) P i j
      have hl' := retire hd hp hl
      have hz' := clear_cover hz (j := j) rfl hp
      rw [← he] at hl' hz' ⊢
      exact ih h₁ hnew hl' hz'

theorem from_keys (q : ℕ) [Fact q.Prime] (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) :
    Enough xs (panel (ZMod q) n N t xs)
      (scan q xs (columns xs.length (keys N t xs)) (identity xs.length) xs).kept := by
  have h := correct (q := q) hd hn ht (List.Subset.refl _) (initial _)
    (us := xs) (fun i _ _ => List.get_mem xs i) (start_cover hn)
  rwa [Matrix.one_mul] at h

end DyadicRank.StoredBit.FastLoop.Pivot
