import MathProofs.TomarPencil.Incidence

/-! A double count at one edge, followed by the parity test for a whole packet. -/
namespace TomarPencil
open Finset

variable {P L : Type*} [DecidableEq P]

def degree (Q : Finset L) (f : L → Finset P) (x : P) :=
  (Q.filter fun e => x ∈ f e).card

theorem count_reverse (Q : Finset L) (f : L → Finset P) (X : Finset P) :
    (∑ x ∈ X, degree Q f x) = ∑ m ∈ Q, (f m ∩ X).card := by
  simp only [degree, inter_comm _ X, ← filter_mem_eq_inter, card_filter]
  rw [sum_comm]

/-- At the two endpoints the multiplicities are the packet degrees. The four singleton
directions S each supply a partner. Of the two remaining eligible directions T,
J are used by the original packet instead. All other multiplicities vanish. -/
theorem endpoint {A : Arc P L} {l : L} (hl : l ∈ A.sec)
    {Q : Finset L} (hs : Q ⊆ A.sec) (hn : l ∉ Q) (hc : Q.card = 9)
    {a b : P} (ha : a ∈ A.pts l) (hb : b ∈ A.pts l)
    {S T J : Finset P} (hS : S ⊆ A.pts l) (hT : T ⊆ A.pts l)
    (s : S.card = 4) (t : T.card = 2) (hj : J ⊆ T)
    {y : P → ℕ} (da : degree Q A.pts a + y a = 3) (db : degree Q A.pts b + y b = 3)
    (h : ∀ x ∈ A.pts l, degree Q A.pts x + (if x ∈ J then 1 else 0) =
      (if a = x then degree Q A.pts a else 0) + (if b = x then degree Q A.pts b else 0) +
      (if x ∈ S then 1 else 0) + (if x ∈ T then 1 else 0)) :
    1 ≤ y a + y b ∧ y a + y b ≤ 3 ∧ J.card + y a + y b = 3 := by
  have meet (m) (hm : m ∈ Q) : (A.pts m ∩ A.pts l).card = 1 := by
    apply unique_card
    simp only [mem_inter]
    exact A.meet m (hs hm) l hl (by rintro rfl; contradiction)
  have u := sum_congr (s₁ := A.pts l) rfl h
  simp only [sum_add_distrib, count_reverse, sum_congr (s₁ := Q) rfl meet,
    ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hS, inter_eq_right.mpr hT,
    inter_eq_right.mpr (Subset.trans hj hT), sum_ite_eq_of_mem _ a _ ha,
    sum_ite_eq_of_mem _ b _ hb, sum_const, hc] at u
  have j := card_le_card hj
  change 9 + _ = _ at u
  omega

/-- If the required local partner counts are supplied by a set of pairs, the dot
product of the deficit vectors counts both ends of each pair. -/
theorem deficit_parity {E : Finset L} {Z : Finset P} (n : E.card = 9)
    (edge : L → Finset P) (sub : ∀ e ∈ E, edge e ⊆ Z)
    (yp yq : P → ℕ) (hp : ∀ z ∈ Z, degree E edge z + yp z = 3)
    (hq : ∑ z ∈ Z, yq z = 9)
    {B : Type*} [DecidableEq L] (pairs : Finset B) (ends : B → Finset L)
    (he : ∀ b ∈ pairs, ends b ⊆ E) (ht : ∀ b ∈ pairs, (ends b).card = 2)
    (h : ∀ e ∈ E, degree pairs ends e + ∑ z ∈ edge e, yq z = 3) :
    (∑ z ∈ Z, yp z * yq z) = 2 * pairs.card := by
  have reverse : (∑ e ∈ E, ∑ z ∈ edge e, yq z) = ∑ z ∈ Z, degree E edge z * yq z := by
    have r (e) (he' : e ∈ E) : (∑ z ∈ edge e, yq z) =
        ∑ z ∈ Z, if z ∈ edge e then yq z else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub _ he')]
    rw [sum_congr rfl r, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const]
    simp [degree]
  have size (b) (hb : b ∈ pairs) : (ends b ∩ E).card = 2 := by
    rw [inter_eq_left.mpr (he b hb), ht b hb]
  have u := sum_congr (s₁ := E) rfl h
  rw [sum_add_distrib, count_reverse, sum_congr rfl size, sum_const, reverse, sum_const, n] at u
  have v := sum_congr (s₁ := Z) rfl (fun z hz => congrArg (· * yq z) (hp z hz))
  simp only [Nat.add_mul, sum_add_distrib, ← mul_sum, hq] at v
  simp at u
  omega

end TomarPencil
