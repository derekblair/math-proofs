import MathProofs.HasseJump.SlotPackedIndex

/-! # Reducing both binary walks and vertex output to grid generation

The remaining machine hypothesis concerns just production of a column
from the caller's code and a bit prefix. Its size bound follows from
the expression. The charge for extraction is independent of the prefix.
-/
namespace HasseJump.Clique.Slots.Packed
open HasseTreedepth Param
open Binary (Word)

variable {A K : Type} [Code A] [DecidableEq K] [Fintype K] {M : CostModel}
  {P : A → Poset} {t : (x : A) → Term (Fin (P x).code.N) K} {j : A → ℕ}
  {T : A → ℕ} {τ : A × Word → ℕ}

theorem reply_time (pres : ∀ x, (t x).Presents true (Covers (P x).code.rel))
    (hj : ∀ x, j x ≤ (P x).code.N)
    (gen : M.Runs (fun q : A × Word => column (t q.1) (j q.1) q.2) τ)
    (cost : ∀ x (w : Word), w.length ≤ 2*(P x).code.N → τ (x,w) ≤ T x) :
    ∃ (time : A × Word → ℕ) (C e : ℕ),
      M.Runs (fun q : A × Word => Machine.reply (t q.1) (j q.1) q.2) time ∧
      ∀ x (w : Word), w.length ≤ 2*(P x).code.N →
        time (x,w) ≤ T x + C * (Packets.extent (P x).code.N (Fintype.card K) (t x).nodes + 1)^e := by
  obtain ⟨u,C,e,read,lim⟩ := column_time M
  refine ⟨fun q => τ q + u (column (t q.1) (j q.1) q.2),C,e,
    M.of_eq (M.comp gen read) ?_,?_⟩
  · intro q
    exact (readColumn_eq (pres q.1) (hj q.1) q.2).symm
  · intro x w hw
    exact Nat.add_le_add (cost x w hw) (lim (t x) (j x) (hj x) w)

theorem walk_time {mode : A → Bool} {arg : A → Word}
    (get : PTS M fun x => (P x).code) (b : PTS M mode) (a : PTS M arg)
    (pres : ∀ x, (t x).Presents true (Covers (P x).code.rel))
    (hj : ∀ x, j x ≤ (P x).code.N)
    (gen : M.Runs (fun q : A × Word => column (t q.1) (j q.1) q.2) τ)
    (cost : ∀ x (w : Word), w.length ≤ 2*(P x).code.N → τ (x,w) ≤ T x) :
    ∃ (overhead : A → ℕ) (C e : ℕ), PolyIn overhead csize ∧
      M.Runs (fun x => BinaryIndex.run (Machine.reply (t x) (j x))
        (2*(P x).code.N) (mode x) (arg x))
        (fun x => overhead x + 2*(P x).code.N *
          (T x + C * (Packets.extent (P x).code.N (Fintype.card K) (t x).nodes + 1)^e)) := by
  obtain ⟨_,C,e,call,bound⟩ := reply_time pres hj gen cost
  have n : PTS M fun x => 2*(P x).code.N := (PTS.const 2).mul (get.comp pts_N)
  obtain ⟨u,poly,run⟩ := BinaryIndex.run_time n b a call bound
    (fun x w _ => (Machine.reply_length (t x) (j x) w).le)
  exact ⟨u,C,e,poly,run⟩

/-- For an optimal list the generator supplies the best size with the grid. -/
theorem optimal_time {arg : A → Word} (get : PTS M fun x => (P x).code) (a : PTS M arg)
    (pres : ∀ x, (t x).Presents true (Covers (P x).code.rel))
    (gen : M.Runs (fun q : A × Word => column (t q.1) (Extrema.best (t q.1)) q.2) τ)
    (cost : ∀ x (w : Word), w.length ≤ 2*(P x).code.N → τ (x,w) ≤ T x) :
    ∃ (overhead : A → ℕ) (C e : ℕ), PolyIn overhead csize ∧
      M.Runs (fun x => Machine.indexedVertices (P x).code (t x) (Extrema.best (t x)) (arg x))
        (fun x => overhead x + 2*(P x).code.N *
          (T x + C * (Packets.extent (P x).code.N (Fintype.card K) (t x).nodes + 1)^e)) := by
  have hj (x : A) : Extrema.best (t x) ≤ (P x).code.N := by
    unfold Extrema.best
    apply Finset.sup_le
    intro i hi
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Fintype.card_fin] at lt
    exact Nat.le_of_lt_succ lt
  obtain ⟨_,C,e,call,bound⟩ := reply_time (j := fun x => Extrema.best (t x)) pres hj gen cost
  obtain ⟨u,poly,run⟩ := Machine.indexed_time t (fun x => Extrema.best (t x)) get a call bound
  exact ⟨u,C,e,poly,run⟩

end HasseJump.Clique.Slots.Packed
