import MathProofs.PolyspacePoset.Embedding

/-! Application of block certificates to the actual balanced traversal. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
  {Q X : Finset α} {w : Finset α → ℚ}

omit [DecidableLT α] in
theorem closed_side {L : Finset α} {d : ℕ} (h : Ideal Q L d) (b : Bool) :
    side b Q L ⊆ Q ∧ Closed b Q (side b Q L) := by
  cases b
  · exact ⟨h.sub,h.down⟩
  refine ⟨sdiff_subset,?_⟩
  intro x hx y hy e
  have m := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hy,fun k => m.2 (h.down _ k _ m.1 e)⟩

theorem Discount.side_sum (h : Discount X w) (sub : Q ⊆ X) (b : Bool) (d : ℕ) :
    (∑ L ∈ ideals Q d, w (side b Q L)) ≤ 2^Q.card * w Q := by
  apply le_trans _ (h.split _ sub b)
  refine sum_le_sum_of_injOn (side b Q) ?_ ?_ ?_ (fun _ _ _ => h.nonneg ..)
  · intro I hi J hj e
    cases b
    · exact e
    have eq := congrArg (fun T => Q \ T) (show Q \ I = Q \ J from e)
    simpa only [Finset.sdiff_sdiff_eq_self (mem_ideals.mp hi).sub,
      Finset.sdiff_sdiff_eq_self (mem_ideals.mp hj).sub] using eq
  · intro s hs
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (closed_side (mem_ideals.mp hl) b).1
  · intro L hl
    exact (ite_eq_left (closed_side (mem_ideals.mp hl) b).2).symm.le

theorem Discount.child (h : Discount X w) (sub : Q ⊆ X) (b : Bool) :
    (∑ L ∈ ideals Q (Q.card/2), 4^(side b Q L).card * w (side b Q L)) ≤
      2 * (4^Q.card * w Q) := by
  let c := Q.card-Q.card/2
  calc
    _ ≤ ∑ L ∈ ideals Q (Q.card/2), 4^c * w (side b Q L) := by
      refine sum_le_sum fun L hl => ?_
      have sz := (mem_ideals.mp hl).size
      have bal := (mem_ideals.mp hl).balance
      have le : (side b Q L).card ≤ c := by cases b <;> simp [side,c] <;> omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) (h.nn _)
    _ ≤ 4^c * (2^Q.card * w Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.side_sum sub b _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (balanced_powers (by dsimp [c]; omega)) (h.nn _)

theorem Discount.candidates (h : Discount X w) (sub : Q ⊆ X) :
    (2:ℚ)^Q.card ≤ 4^Q.card * w Q := by
  have k := mul_le_mul_of_nonneg_left (h.scan sub) (by positivity : (0:ℚ) ≤ 2^Q.card)
  rwa [mul_one,← mul_assoc,← mul_pow,show (2:ℚ)*2 = 4 by norm_num] at k

theorem Block.work {p : ℚ} (h : Block X p) {xs : List α}
    (hn : xs.Nodup) (sub : X ⊆ xs.toFinset) (fuel : ℕ) (A : Finset α) :
    (PolyspacePoset.work xs fuel X A : ℚ) ≤ overhead X.card * (4^X.card * p) := by
  obtain ⟨w,k,e⟩ := h
  have g := work_by (fun S (_ : Unit) => S ⊆ X) (fun S _ => 4^S.card * w S)
    (fun _ _ => ()) (fun t => k.candidates t) (fun t _ r => r.trans t)
    (fun t => k.child t) hn sub (m := ()) (Subset.refl _) fuel A
  exact g.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity))
    (by unfold overhead; positivity))

end PolyspacePoset.Volume
