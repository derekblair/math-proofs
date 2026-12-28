import MathProofs.HasseJump.AnnotationDense

/-! # Regrouping coefficients without ordering a computed support

At every node the same grid contains every key of positive multiplicity.
At the root the same summation operation reads one accepted column.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open Binary (Word value)
open Finset

attribute [local instance] rawFintype

variable {A : Type} {d : ℕ} {xs : Entries A} {l : Ledger A} {p : Word}

def collect (d : ℕ) (xs : Entries A) (test : A → Bool) : Word :=
  takeB d ((xs.map fun x => bif test x.1 then x.2 else []).foldl Binary.add [])

theorem collect_length (d : ℕ) (xs : Entries A) (test : A → Bool) :
    (collect d xs test).length = d := by simp [collect,takeB]

theorem Models.collect (h : Models d xs l p) (test : A → Bool) :
    Same d (value (Dense.collect d xs test)) (l.eval p fun u => if test u then 1 else 0) := by
  refine Same.trans ?_ (h (fun u => if test u then 1 else 0))
  unfold Dense.collect
  have le := CountWord.reduce d ((xs.map fun x => bif test x.1 then x.2 else []).foldl
    Binary.add [])
  rw [Binary.sum_words,Binary.value,zero_add,List.map_map] at le
  have eq : (fun x : A × Word => value (bif test x.1 then x.2 else [])) =
      (fun x => value x.2 * (if test x.1 then 1 else 0)) := by
    funext x
    cases test x.1 <;> simp [Binary.value]
  simp only [Function.comp_def] at le
  rw [eq] at le
  exact le

variable [DecidableEq A]

def pack (d : ℕ) (us : List A) (xs : Entries A) : Entries A :=
  us.map fun u => (u,collect d xs (fun x => decide (x = u)))

private theorem expand (l : Ledger A) (p : Word) (us : List A) (nd : us.Nodup)
    (covers : ∀ x ∈ l.query p, x.1 ∈ us) (f : A → ℕ) :
    (us.map fun u => l.coeff p u * f u).sum = l.eval p f := by
  rw [← List.sum_toFinset _ nd]
  simp only [Ledger.coeff,Ledger.eval,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x.1 (List.mem_toFinset.mpr (covers x hx))]
  · rw [if_pos rfl,mul_one]
  · intro y _ ne
    rw [if_neg (Ne.symm ne),mul_zero,zero_mul]

theorem Models.pack (h : Models d xs l p) (us : List A) (nd : us.Nodup)
    (covers : ∀ x ∈ l.query p, x.1 ∈ us) : Models d (Dense.pack d us xs) l p := by
  intro f
  rw [← expand l p us nd covers f]
  clear covers nd
  induction us with
  | nil => exact Same.refl _ _
  | cons u us ih =>
    have one : Same d (value (Dense.collect d xs fun x => decide (x = u))) (l.coeff p u) := by
      simpa only [Ledger.coeff,decide_eq_true_eq] using h.collect (fun x => decide (x = u))
    simp only [Dense.pack,dot,List.map_cons,List.sum_cons] at ih ⊢
    exact (one.mul (Same.refl _ (f u))).add ih

noncomputable def grid (K : Type) [Fintype K] (n : ℕ) : List (Row K) :=
  (univ : Finset (Report K)).toList.product (List.range (n+1))

variable {K : Type} [DecidableEq K] [Fintype K] {n : ℕ}

theorem pack_table {ks : List K} (all : ∀ i, i ∈ ks) {t : Term (Fin n) K} (valid : t.Valid)
    {ys : Entries (Row K)} (h : Models d ys (table ks t) p) :
    Models d (pack d (grid K n) ys) (table ks t) p := by
  refine h.pack (grid K n) ((nodup_toList _).product List.nodup_range) ?_
  intro x hx
  have size := (stored_size all valid hx).trans (card_le_univ t.verts)
  rw [Fintype.card_fin] at size
  exact List.mem_product.mpr ⟨mem_toList.mpr (mem_univ _),
    List.mem_range.mpr (Nat.lt_succ_of_le size)⟩

end HasseJump.Clique.Verifier.Sparse.Dense
