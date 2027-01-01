import MathProofs.DyadicRank.StoredFastLoopTape
import MathProofs.DyadicRank.StoredFastLoopCorrect

/-! Removing the unused list preserves both the order of the names
and the number of inspected pivot positions. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {q n : ℕ} [Fact q.Prime] {xs us : List ℕ} {N : Rows} {t : Shore}
variable {cs : List (List ℕ)} {m : Array ℕ}

theorem unguarded (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n)
    (hc : cs ⊆ columns xs.length (keys N t xs))
    {P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)} (hm : Holds m P)
    (hl : Live xs (P * panel (ZMod q) n N t xs) us) :
    (drive q xs cs m).result = scan q xs cs m us := by
  induction cs generalizing m us P with
  | nil => rfl
  | cons c cs ih =>
    have h₀ := hc List.mem_cons_self
    have h₁ : cs ⊆ columns xs.length (keys N t xs) :=
      fun _ h => hc (List.mem_cons_of_mem _ h)
    let j : Fin n := ⟨label xs.length c,label_lt ht h₀⟩
    let A := P * panel (ZMod q) n N t xs
    have hv := sample_eq (t := t) hn hm j (column_perm h₀).2
    simp only [drive,scan]
    split
    next hf => simp only [hf, ih h₁ hm hl]
    next k hf =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      let i : Fin xs.length := ⟨k,hk⟩
      have hp : A i j ≠ 0 := by
        have h := List.find?_some hf
        rw [show k = i.val from rfl, hv i] at h
        simpa [ZMod.val_eq_zero,A] using h
      have hget : xs[k]?.getD 0 = xs.get i := by rw [List.getElem?_eq_getElem hk]; rfl
      have hl' := retire hd hp hl
      rw [← transformed (N := N) (t := t) P i j] at hl'
      simp only [hf, hget, hl i j hp, ↓reduceIte,clear_eq]
      rw [ih h₁ (advance hm hv i hp) hl']

theorem batch_eq (hd : xs.Nodup) (hn : simple N xs) :
    (batch q N t xs).result =
      scan q xs (columns xs.length (keys N t xs)) (identity xs.length) xs :=
  unguarded hd hn (le_refl t.2) (List.Subset.refl _) (initial _)
    (fun i _ _ => List.get_mem xs i)

end DyadicRank.StoredBit.FastLoop.Pivot
