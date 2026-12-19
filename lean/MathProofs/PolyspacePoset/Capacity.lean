import MathProofs.PolyspacePoset.Jumps
import Mathlib.Data.Nat.Choose.Bounds

/-! Widths and cardinalities for actual bins and insertion workspaces.
All indicator scores below are natural numbers. Bounds on sums also
cover sub-sums in any traversal order, since all terms are nonnegative. -/

namespace PolyspacePoset

open Finset

variable {α β : Type} [DecidableEq α]
variable {Q A : Finset α} {n k m j : ℕ}

theorem tokens_card (Q : Finset α) : (tokens Q).card ≤ Q.card+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)

theorem keys_card (hq : Q.card ≤ n) (hm : m ≤ n) : (keys Q m).card ≤ (n+1)^3 := by
  have h := (tokens_card Q).trans (Nat.add_le_add_right hq 1)
  rw [keys,card_product,card_product,card_range,show (n+1)^3 = (n+1)*((n+1)*(n+1)) by ring]
  exact Nat.mul_le_mul h (Nat.mul_le_mul h (by omega))

theorem grid_card (hq : Q.card + A.card ≤ n) : (domain Q A).card ≤ (n+1)^4 := by
  rw [domain,card_product,card_range,pow_succ']
  exact Nat.mul_le_mul (by omega) (keys_card (by omega) hq)

theorem cache_cells (S : Finset β) (f : β → ℕ) : (cache S f).card = S.card :=
  Multiset.card_map ..

theorem cache_bound [DecidableEq β] {S : Finset β} {f : β → ℕ} {b : ℕ}
    (hf : ∀ x ∈ S, f x ≤ b) (x : β) : lookup (cache S f) x ≤ b := by
  by_cases h : x ∈ S
  · rw [cache_hit h]; exact hf x h
  unfold lookup cache
  rw [Multiset.map_map]
  change ∑ y ∈ S, (if y = x then f y else 0) ≤ b
  simp [h]

theorem afterPut_bound {g : Key α → ℕ} {b : ℕ} (hg : ∀ u, g u ≤ b)
    (u : Key α) (hu : u ∈ keys Q m) : afterPut m g u ≤ (m+1)*b := by
  have h := mem_range.mp (mem_product.mp (mem_product.mp hu).2).2
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (hg _))
    (Nat.mul_le_mul_left _ (hg _))) (hg _)).trans ?_
  rw [← Nat.add_mul,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem pull_bound (R : Finset α) (hm : m + j ≤ n) {g : Key α → ℕ}
    {b : ℕ} (hg : ∀ u, g u ≤ b) (u : Key α) :
    pull R m j g u ≤ (n+1)^j * b := by
  induction j generalizing b g with
  | zero => simpa [pull] using hg u
  | succ j ih =>
    rw [pull,pow_succ,Nat.mul_assoc]
    apply ih (by omega)
    intro v
    exact cache_bound (fun x hx => (afterPut_bound hg x hx).trans
      (Nat.mul_le_mul_right b (by omega))) v

def limit (n : ℕ) := 2^(n+n*n+1)

theorem limit_pos (n : ℕ) : 1 ≤ limit n := by change 0 < 2^_; positivity

theorem limit_mono {m n : ℕ} (h : m ≤ n) : limit m ≤ limit n :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
    (Nat.add_le_add h (Nat.mul_le_mul h h)) 1)

theorem falling_bound (ha : m ≤ n) (hk : k ≤ n) : falling m k ≤ limit n := by
  have le := Nat.mul_le_mul ((Nat.choose_le_two_pow m k).trans
    (Nat.pow_le_pow_right (by decide) ha)) (Nat.factorial_le hk)
  exact le.trans (count_bits n).le

theorem pull_power (hj : j ≤ n) : (n+1)^j ≤ limit n := by
  have le : n+1 ≤ 2^n := Nat.lt_two_pow_self
  apply (Nat.pow_le_pow_left le j).trans
  rw [← pow_mul,limit]
  have := Nat.mul_le_mul_left n hj
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable [PartialOrder α] [DecidableLT α]

omit [DecidableLT α] in
theorem row_bound (hq : Q.card + A.card ≤ n) (k : ℕ) : (words Q A k).card ≤ limit n :=
  (row_le Q A k).trans ((count_bits _).le.trans
    (limit_mono ((card_union_le Q A).trans hq)))

theorem scores_bound (hq : Q.card + A.card ≤ n) (k : ℕ)
    {g : Key α → ℕ} {b : ℕ} (hg : ∀ u, g u ≤ b) :
    scores Q A k g ≤ limit n * b := by
  calc
    _ ≤ ∑ _ ∈ words Q A k, b := sum_le_sum fun _ _ => hg _
    _ = (words Q A k).card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right b (row_bound hq k)

theorem hit_bound [DecidableEq β] (u v : β) : hit u v ≤ 1 := by
  unfold hit
  split <;> decide

theorem score_bin_bound (hq : Q.card + A.card ≤ n) (k : ℕ) (u : Key α) :
    scores Q A k (hit u) ≤ limit n := by
  simpa using scores_bound hq k (hit_bound u)

/-- Any subset of the contributions accumulated at a non-leaf fits in
the same field as the finished bin. -/
theorem partial_bin_bound (f : Family Q A) (hq : Q.card + A.card ≤ n)
    {d : ℕ} (hd : d < Q.card) {S : Finset (Finset α)} (hs : S ⊆ ideals Q d)
    (k : ℕ) (u : Key α) :
    (∑ L ∈ S, let R := Q \ L
              let E := early R A
              splitScore L R E.card (scores L E) (scores R (A \ E)) k (hit u)) ≤ limit n := by
  have h := score_bin_bound hq k u
  rw [scores_split f hd] at h
  exact (sum_le_sum_of_subset hs).trans h

/-- One unguarded inner summand. Even a zero outer multiplicity cannot
hide an oversized independently evaluated right factor. -/
theorem inner_operands (hr : Q.card + A.card ≤ n) (hk : k ≤ n)
    (he : m ≤ n) {r i : ℕ} (hr' : r ≤ k-i)
    (g : Key α → ℕ) (hg : ∀ v, g v ≤ 1) :
    (m-i).choose (k-i-r) * scores Q A r (pull Q (Q.card+r) (k-i-r) g) ≤ limit n ^ 3 := by
  have a : (m-i).choose (k-i-r) ≤ limit n := by
    apply (Nat.choose_le_two_pow ..).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : ∀ u, pull Q (Q.card+r) (k-i-r) g u ≤ limit n := by
    intro u
    have e := pull_bound Q (m := Q.card+r) (j := k-i-r) (n := 2*n) (by omega) hg u
    rw [Nat.mul_one] at e
    have le : 2*n+1 ≤ 2^(n+1) := by
      rw [pow_succ]; have := Nat.lt_two_pow_self (n := n); omega
    apply e.trans
    apply (Nat.pow_le_pow_left le _).trans
    rw [← pow_mul,limit]
    have aux := Nat.mul_le_mul_left (n+1) (show k-i-r ≤ n by omega)
    exact Nat.pow_le_pow_right (by decide) (aux.trans (by rw [Nat.add_mul,one_mul]; omega))
  rw [show limit n ^ 3 = limit n * (limit n * limit n) by ring]
  exact Nat.mul_le_mul a (scores_bound hr r c)

end PolyspacePoset
