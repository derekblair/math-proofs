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

/-- Each node names at most three cells, even counting the input cells. -/
lemma Cmd.card_cells_le_size_mul {A : Type} [DecidableEq A] (p : Cmd A) :
    p.cells.card ≤ 3 * p.size := by
  induction p with
  | nop => simp [cells]
  | gate f a b c =>
    simp only [cells,size]
    have := card_insert_le a ({b,c} : Finset A)
    have := card_insert_le b ({c} : Finset A)
    simp only [card_singleton] at *
    omega
  | seq p q hp hq =>
    simp only [cells,size]
    have := card_union_le p.cells q.cells
    omega
  | test a p q hp hq =>
    simp only [cells,size]
    have := card_insert_le a (p.cells ∪ q.cells)
    have := card_union_le p.cells q.cells
    omega
  | loop k a p hp =>
    simp only [cells,size]
    have := card_insert_le a p.cells
    omega

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq I]

/-- Recovery with no kit hypothesis. The charge conservatively includes both branches. -/
theorem cell_recover_fallback (I : Type) [Fintype I] [Emit.Enum I] [DecidableEq I]
    (b : ℕ) (o : Emit.Order V) (J K : ℕ) :
    let e := recoverWidth n₀ b
    let j := recoverDepth n₀
    let opt : ℕ → Cmd (RunCell V I b e) := fun _ => fallFirst I o (arithmetic e) j
    let C := fallCode n₀ e n₀ j + 2
    (recoverCmd o J K (arithmetic e) j opt).size ≤
      recoverCode n₀ (Fintype.card I) b J K e j C ∧
    (recoverWork (recoverCmd o J K (arithmetic e) j opt)).card ≤
      frontCells n₀ (Fintype.card I) b + fallCells n₀ e n₀ j + selCells n₀ e +
        n₀ * (3 * C) ∧
    ∀ (a : Instance V I b) (s : Store (RunCell V I b e)), Loaded V I b a (fun z => s (.inl z)) →
      let depth := (depthWord V I b J).map fun z => s (.inl z)
      let budget := (budgetWord V I b K).map fun z => s (.inl z)
      let t := cap V (Meter.number depth)
      let d := min (Meter.number budget) n₀
      let g := obstructionGates n₀ (Fintype.card I) b t
      let r := (searchBits o (oracleNet V I b t) (fields a) (Meter.number budget)).value
      ∃ s' u, Runs (recoverCmd o J K (arithmetic e) j opt) s s' u ∧
        (∀ l, s' (answerAt l) = packed e (optimizeAfter a (Meter.number depth) r) l) ∧
        (if ∃ S, Fits (a.N.Admits a.w (Meter.number depth)) univ (Meter.number budget) S then
          Answer a.w (optimizeAfter a (Meter.number depth) r)
        else optimizeAfter a (Meter.number depth) r = none) ∧
        u ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d + contFee n₀ e j +
          (1 + fallTime n₀ e j) := by
  let e := recoverWidth n₀ b
  let j := recoverDepth n₀
  let opt : ℕ → Cmd (RunCell V I b e) := fun _ => fallFirst I o (arithmetic e) j
  have code : ∀ t, (opt t).size ≤ fallCode n₀ e n₀ j + 2 :=
    fun _ => fallFirst_size o (arithmetic e) j
  obtain ⟨hc,hr,run⟩ := cell_recover o J K opt _ code
    (fallback_optimizes o _ (Nat.le_pow_clog (by norm_num) _) (fall_width n₀ b))
  refine ⟨hc,hr.trans (Nat.add_le_add_left ?_ _),run⟩
  have bound := sum_le_sum (s := range n₀) fun t _ =>
    (opt t).card_cells_le_size_mul.trans (Nat.mul_le_mul_left 3 (code t))
  simpa using bound

end ATSPCore.Cells
