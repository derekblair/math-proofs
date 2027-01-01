import MathProofs.DyadicRank.StoredFastLoopTape
import MathProofs.DyadicRank.StoredFastLoopCorrect
import MathProofs.DyadicRank.StoredPivotReplay

/-! Interpret the numeric transcript. Replay corrects a target row
using the saved normals, with no choice of coefficients at runtime.
The out-of-range branch is unreachable on the emitted tape. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot
open StoredPivot (value)
variable {q n a : ℕ} [Fact q.Prime] {xs : List ℕ} {N : Rows} {t : Shore}

def replay (A : Matrix (Fin a) (Fin n) (ZMod q)) (w : Fin n → ZMod q) :
    List Record → (Fin a → ZMod q) → Fin a → ZMod q
  | [], c => c
  | e :: es, c =>
    if h : e.target < n then
      replay A w es (StoredPivot.correct A w c ⟨e.target,h⟩ (fun i => cell e.norm i.val))
    else replay A w es c

theorem correct_row (P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q))
    (w : Fin n → ZMod q) (b d : Fin xs.length → ZMod q)
    (i : Fin xs.length) (j : Fin n)
    (he : ∀ y, w y - value (panel (ZMod q) n N t xs) b y =
      value (P * panel (ZMod q) n N t xs) d y) (y : Fin n) :
    let A := panel (ZMod q) n N t xs
    w y - value A (StoredPivot.correct A w b j (fun k => P i k / (P * A) i j)) y =
      value (residual (P * A) i j) d y := by
  simpa only [StoredPivot.sample_eq, panel] using
    StoredPivot.correct_step (fun u : Fin xs.length => supports n N t (xs.get u)) P w b d i j he y

set_option maxHeartbeats 800000 in
theorem replay_spec (hn : simple N xs) (ht : t.2 ≤ n) {cs : List (List ℕ)}
    (hc : cs ⊆ columns xs.length (keys N t xs)) {m : Array ℕ}
    {P : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)} (hm : Holds m P)
    (hz : Covered (P * panel (ZMod q) n N t xs) cs)
    (w : Fin n → ZMod q) (b d : Fin xs.length → ZMod q)
    (he : ∀ y, w y - value (panel (ZMod q) n N t xs) b y =
      value (P * panel (ZMod q) n N t xs) d y) :
    let A := panel (ZMod q) n N t xs
    ∀ y, value A (replay A w (drive q xs cs m).tape b) y = w y := by
  induction cs generalizing P m b with
  | nil =>
    intro A y
    have h := he y
    have h0 : value (P * panel (ZMod q) n N t xs) d y = 0 := by
      simp [value,hz y (by simp)]
    rw [h0] at h
    exact (sub_eq_zero.mp h).symm
  | cons c cs ih =>
    have h₀ := hc List.mem_cons_self
    have h₁ : cs ⊆ columns xs.length (keys N t xs) :=
      fun _ h => hc (List.mem_cons_of_mem _ h)
    let j : Fin n := ⟨label xs.length c,label_lt ht h₀⟩
    let A := P * panel (ZMod q) n N t xs
    have hv := sample_eq (t := t) hn hm j (column_perm h₀).2
    simp only [drive]
    split
    next hf =>
      have hzero (x : Fin xs.length) : A x j = 0 := by
        have h := List.find?_eq_none.mp hf x.val (List.mem_range.mpr x.isLt)
        simpa [hv x,ZMod.val_eq_zero,A] using h
      exact ih h₁ hm (pass_cover hz rfl hzero) b he
    next k hf =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      let i : Fin xs.length := ⟨k,hk⟩
      have hp : A i j ≠ 0 := by
        have h := List.find?_some hf
        rw [show k = i.val from rfl, hv i] at h
        simpa [ZMod.val_eq_zero,A] using h
      have hz' := clear_cover hz (j := j) rfl hp
      have hb := correct_row (N := N) (t := t) P w b d i j he
      dsimp only at hb
      rw [← transformed (N := N) (t := t) P i j] at hz' hb
      rw [show k = i.val from rfl]
      simp only [replay, label_lt ht h₀, ↓reduceDIte, clear_eq,
        norm_eq hm hv i hp, ZMod.natCast_zmod_val]
      exact ih h₁ (advance hm hv i hp) hz' _ hb

end DyadicRank.StoredBit.FastLoop.Pivot
