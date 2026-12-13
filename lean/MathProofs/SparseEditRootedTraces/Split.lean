import MathProofs.SparseEditRootedTraces.Walks

/-! Reversing a row into a column, and enumerating two short frontiers. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem split_walk (G : Graph V) (i j : ℕ) (e f : Dart V) :
    walks G (i+j) e f = ∑ z, walks G i e z * walks G j z f := by
  induction i generalizing e with
  | zero => simp [walks]
  | succ i ih =>
    rw [Nat.succ_add, walks]
    simp only [ih, walks, sum_mul]
    rw [sum_comm]

theorem one_step (G : Graph V) (e f : Dart V) :
    walks G 1 e f = if f ∈ steps G e then 1 else 0 := by simp [walks]

theorem backwards (G : Graph V) (h : ℕ) (e f : Dart V) :
    walks G h e f = walks G h f.swap e.swap := by
  induction h generalizing e f with
  | zero => simp [walks, eq_comm]
  | succ h ih =>
    rw [walks, split_walk G h 1]
    symm
    rw [← sum_subset (subset_univ ((steps G e).image Prod.swap)) (by
      intro p _ hp
      have hn : e.swap ∉ steps G p := by
        intro hm
        apply hp
        refine mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap _⟩
        simp only [step_iff, Prod.fst_swap, Prod.snd_swap] at hm ⊢
        rw [edge_comm e.1, edge_comm p.2]
        exact ⟨hm.2.2.2, hm.2.1.symm, Ne.symm hm.2.2.1, hm.1⟩
      simp [one_step, hn])]
    rw [sum_image Prod.swap_injective.injOn]
    apply sum_congr rfl
    intro p hp
    have hr : e.swap ∈ steps G p.swap := by
      simp only [step_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      rw [edge_comm p.2, edge_comm e.2]
      exact ⟨hp.2.2.2, hp.2.1.symm, Ne.symm hp.2.2.1, hp.1⟩
    simp only [one_step, hr, ↓reduceIte, mul_one, ← ih]

/-- D is the branching bound, one less than the degree cap. -/
def Bounded (G : Graph V) (d : ℕ) : Prop := ∀ x, (adj G x).card ≤ d

theorem branches {G : Graph V} {D : ℕ} (hg : Bounded G (D+1)) (e : Dart V) :
    (steps G e).card ≤ D := by
  unfold steps
  split
  next he =>
    have h : e.1 ∈ adj G e.2 := mem_adj.mpr (by rw [edge_comm]; exact he)
    apply card_image_le.trans
    rw [card_erase_of_mem h]
    exact Nat.sub_le_iff_le_add.mpr (hg e.2)
  next => simp

/-- Each occurrence records one walk, retaining only its terminal dart. -/
def front (G : Graph V) : ℕ → Dart V → Multiset (Dart V)
  | 0, e => {e}
  | t+1, e => (steps G e).val.bind (front G t)

theorem multiplicity (G : Graph V) (i : ℕ) (e f : Dart V) :
    ((front G i e).count f : ℤ) = walks G i e f := by
  induction i generalizing e with
  | zero => by_cases h : e = f <;> simp [front, walks, h, Ne.symm]
  | succ i ih =>
    rw [front, Multiset.count_bind, walks]
    change (↑(∑ p ∈ steps G e, (front G i p).count f) : ℤ) = _
    simp only [Nat.cast_sum, ih]

theorem front_size {G : Graph V} {D : ℕ} (hg : Bounded G (D+1)) (i : ℕ) (e : Dart V) :
    (front G i e).card ≤ D^i := by
  induction i generalizing e with
  | zero => simp [front]
  | succ i ih =>
    rw [front, Multiset.card_bind, pow_succ']
    change (∑ p ∈ steps G e, (front G i p).card) ≤ _
    exact (sum_le_card_nsmul _ _ _ (fun p _ => ih p)).trans
      (by simpa using Nat.mul_le_mul_right (D^i) (branches hg e))

theorem walk_size {G : Graph V} {D : ℕ} (hg : Bounded G (D+1)) (i : ℕ) (e f : Dart V) :
    0 ≤ walks G i e f ∧ walks G i e f ≤ (D : ℤ)^i := by
  rw [← multiplicity]
  have hb := (Multiset.count_le_card f (front G i e)).trans (front_size hg i e)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast hb⟩

def join (G : Graph V) (i j : ℕ) (e f : Dart V) : ℤ :=
  let u := front G i e
  let v := front G j f.swap
  ∑ z ∈ u.toFinset, (u.count z : ℤ) * (v.count z.swap : ℤ)

theorem join_eq (G : Graph V) (i j : ℕ) (e f : Dart V) :
    join G i j e f = walks G (i+j) e f := by
  rw [split_walk, join]
  simp only [multiplicity, ← backwards G j _ f]
  apply sum_subset (subset_univ _)
  intro z _ hz
  rw [← multiplicity, Multiset.count_eq_zero.mpr (by simpa using hz)]
  simp

end SparseEdit
