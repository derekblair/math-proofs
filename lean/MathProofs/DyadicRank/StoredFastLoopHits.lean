import MathProofs.DyadicRank.StoredFastLoopRuns

/-! Reading one quotient in the unsorted stream. A compacted row gives
one contribution or none. No order on the targets within a row is used. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {a b j : ℕ} {xs : List ℕ} {N : Rows} {t : Shore}

def simple (N : Rows) (xs : List ℕ) := ∀ x ∈ xs, (N x).Nodup

def hit (t : Shore) (ys : List ℕ) (j : ℕ) : Prop :=
  j ∈ ys ∧ t.1 ≤ j ∧ j < t.2

instance (t : Shore) (ys : List ℕ) (j : ℕ) : Decidable (hit t ys j) := by
  unfold hit
  infer_instance

theorem single (t : Shore) (ys : List ℕ) (j : ℕ) (hn : ys.Nodup) (hb : b < a) :
    fibre a j ((ys.filter fun k => decide (t.1 ≤ k ∧ k < t.2)).map fun k => k*a+b) =
      if hit t ys j then [j*a+b] else [] := by
  induction ys with
  | nil => simp [fibre,hit]
  | cons y ys ih =>
    obtain ⟨hy,htail⟩ := List.nodup_cons.mp hn
    by_cases hj : y = j
    · subst y
      by_cases h : t.1 ≤ j ∧ j < t.2
      · simp only [List.filter_cons, decide_eq_true_eq, h, and_self, ↓reduceIte, List.map_cons]
        simp only [fibre, List.filter_cons, hit_key_div (by omega) hb, decide_eq_true_eq, eq_self, ↓reduceIte]
        unfold fibre at ih
        rw [ih htail]
        simp [hit,hy,h]
      · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte]
        rw [ih htail]
        simp [hit,h]
    · by_cases h : t.1 ≤ y ∧ y < t.2
      · simp only [List.filter_cons, decide_eq_true_eq, h, and_self, ↓reduceIte, List.map_cons]
        simp only [fibre, List.filter_cons, hit_key_div (by omega) hb, decide_eq_true_eq, hj, ↓reduceIte]
        exact (ih htail).trans (by simp [hit,Ne.symm hj])
      · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte]
        exact (ih htail).trans (by simp [hit,Ne.symm hj])

theorem fibre_sum {K : Type} [AddCommMonoid K] (f : ℕ → K) (j : ℕ) (t : Shore)
    (hn : simple N xs) (hb : b + xs.length ≤ a) :
    ((fibre a j (inspect N t a xs b).keys).map (fun k => f (k%a))).sum =
      ∑ i : Fin xs.length, if hit t (N (xs.get i)) j then f (b+i.val) else 0 := by
  induction xs generalizing b with
  | nil => simp [inspect, fibre]
  | cons x xs ih =>
    rw [List.length_cons] at hb
    have h : b < a := by omega
    have ht := ih (b := b+1) (fun y hy => hn y (List.mem_cons_of_mem x hy)) (by omega)
    rw [inspect]
    simp only [fibre, List.filter_append, List.map_append, List.sum_append]
    unfold fibre at ht
    rw [ht]
    have hs := single t (N x) j (hn x List.mem_cons_self) h
    unfold fibre at hs
    rw [hs]
    erw [Fin.sum_univ_succ (n := xs.length)]
    simp only [List.get_cons_zero, Fin.val_zero, Nat.add_zero, List.get_cons_succ',
      Fin.val_succ, show ∀ i, b+1+i = b+(i+1) by intro i; omega]
    by_cases he : hit t (N x) j
    · simp [he,hit_key_mod h]
    · simp [he]

end DyadicRank.StoredBit.FastLoop.Pivot
