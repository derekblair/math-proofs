import MathProofs.ATSPCore.CellDispatch

/-! A value-level implementation of the kit interface at the full fallback cost.
The prepared ports are redundant here. This gives no structured running time. -/
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {b e : ℕ}
local notation "n₀" => Fintype.card V
set_option synthInstance.maxSize 256

variable [DecidableEq V]

omit [Fintype I] in
lemma fallFirst_size (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    (fallFirst (b := b) I o c j).size ≤ fallCode n₀ e n₀ j + 2 := by
  unfold fallFirst
  split
  · simp [Cmd.size]
  next a₀ _ _ =>
    have := fall_code (b := b) o c n₀ j a₀
    simp only [Cmd.size,put,size_rename]
    omega


/-- The same command at every depth. The extra step initializes the zero cell. -/
theorem fallback_optimizes (o : Emit.Order V) (c : Arithmetic e) {j : ℕ}
    (hj : n₀ - 1 ≤ 2^j) (width : (n₀ : ℤ) * 2^b < 2^e) :
    Optimizes (fun _ => fallFirst (b := b) I o c j) (fun _ => 1 + fallTime n₀ e j) := by
  intro a L m S s hn loaded fits big _ _
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  have clean := (a.N.admits_iff a.w).mp fits.2.2
  have valid := Stream.overlay_optimum
    ((clamp_walks _ S (card_le_univ S) L).trans clean.2) (by convert big; rfl) (a.N.canonical_valid a.w clean)
  obtain ⟨a₀,rest,ho⟩ : ∃ a₀ rest, o.items = a₀ :: rest := by
    cases e : o.items with
    | nil =>
      have := o.count
      rw [e] at this
      simp at this
      omega
    | cons a₀ rest => exact ⟨a₀,rest,rfl⟩
  have fall_eq : (fallFirst (b := b) I o c j : Cmd (RunCell V I b e)) =
      .seq (put false (fallAt (.word .zero))) ((fallCmd o c n₀ j a₀).rename fallAt) := by
    unfold fallFirst
    rw [ho]
  set s₃ := Function.update s (fallAt (.word .zero)) false with hs₃
  have put₃ : Runs (put false (fallAt (I := I) (.word .zero))) s s₃ 1 := Runs.gate _ _ _ _ s
  have priced : Priced a.w fun x => s₃ (fallAt x) := by
    refine ⟨by rw [hs₃]; exact Function.update_self ..,fun u v i => ?_⟩
    have ne : (fallAt (FallCell.price u v i) : RunCell V I b e) ≠ fallAt (.word .zero) :=
      fun h => by cases fallAt_injective h
    rw [hs₃,Function.update_of_ne ne]
    exact loaded.input (.inl (u,v,i))
  obtain ⟨sf,uf,rf,bf,-,vf⟩ := fall_run o c a.price width hj a₀ _ priced
  obtain ⟨s₄,r₄,e₄,-⟩ := Runs.rename fallAt_injective rf s₃ fun _ => rfl
  have r₅ : Runs (fallFirst I o c j) s s₄ (1+uf) := by
    rw [fall_eq]
    exact put₃.seq r₄
  refine ⟨s₄,_,r₅,Nat.add_le_add_left bf 1,fun l => ?_⟩
  have ans : s₄ (answerAt l) = sf (.best l) := e₄ (.best l)
  rw [ans,vf l,Fallback.hopSolve_eq a.w hj,
    Fallback.minimum_unique a.w (Fallback.optimum a.w a₀) valid]
  rfl

end ATSPCore.Cells
