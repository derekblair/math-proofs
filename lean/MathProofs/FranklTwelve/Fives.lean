import MathProofs.FranklTwelve.Slices
import MathProofs.FranklHeightSix.Small
import Mathlib.Tactic.IntervalCases

/-!
# The last two five-set configurations on twelve points

The supports and weights are rows 29 and 33 of Table I in Vučković–Živković (2017).
We first assume the absence of smaller nonempty members. Row 29 rules out two
five-sets with union of size six. Thus at a four-point base of row 33 at most
one singleton trace is possible. We check the inequalities needed here directly,
without assuming the computed minima of Table IV.
-/

namespace FranklHeightSix.VZ

open Finset Poonen VaughanCert BM11Cert

variable {F : Finset (Finset ℕ)} {h : ℕ}

abbrev row29 : Row :=
  ⟨6, 3, 1, wt6 1 1 1 1 1 1, [31, 47, 63],
   [0, 1, 2, 4, 8, 16, 32, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48,
    7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56,
    15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 31, 47, 55, 59, 61, 62, 63]⟩

abbrev row33 : Row := ⟨5, 4, 2, wt5 1 1 1 1 1, [31], ord_unif5⟩

theorem valid29 : row29.Valid := by
  refine ⟨?_, ?_, by decide⟩
  · intro s
    change wt6 1 1 1 1 1 1 (encFin (m := 6) s) = s.card
    rw [Vaughan.sum_fin_eq_wt6]
    have h : (![1, 1, 1, 1, 1, 1] : Fin 6 → ℕ) = fun _ => 1 := by
      funext i
      fin_cases i <;> rfl
    simp [h]
  · intro x hx
    have h : ∀ i : Fin 64, i.val ∈ row29.order := by decide
    exact h ⟨x, hx⟩

theorem valid33 : row33.Valid := by
  refine ⟨?_, hord_unif5, by decide⟩
  intro s
  change wt5 1 1 1 1 1 (encFin (m := 5) s) = s.card
  rw [Vaughan.sum_fin_eq_wt5]
  have h : (![1, 1, 1, 1, 1] : Fin 5 → ℕ) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [h]

private theorem test29_2 : row29.check 2 5 = true := rfl
private theorem test29_3 : row29.check 3 5 = true := rfl
private theorem test29_4 : row29.check 4 5 = true := rfl
private theorem test29_5 : row29.check 5 5 = true := rfl

theorem row29_bound (hd : ∀ A ∈ F, 5 ≤ A.card)
    (k : ℕ) (hk : k ≤ 12 - row29.m) (B : Finset ℕ) (c : row29.Cube F k B) :
    (row29.target k : ℤ) ≤ row29.share k B := by
  apply c.simple valid29 hd
  change k ≤ 6 at hk
  interval_cases k
  · rfl
  · rfl
  · exact test29_2
  · exact test29_3
  · exact test29_4
  · exact test29_5
  · rfl

/-- A code from a specified set of coordinates of the support. -/
theorem gen {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e)
    (s : Finset (Fin m)) (hs : s.image e ∈ F) {a : ℕ} (ha : encFin s = a) :
    ∃ X ∈ F, X ⊆ univ.image e ∧ encFin (pullFin e X) = a :=
  ⟨_, hs, image_mono e (subset_univ s), (BM11.BM11Ctx.encFin_pullFin_image he s).trans ha⟩

theorem enumerate {S : Finset ℕ} {m : ℕ} (hs : S.card = m) :
    ∃ e : Fin m → ℕ, Function.Injective e ∧ univ.image e = S := by
  let p := (equivFinOfCardEq hs).symm
  refine ⟨fun i => p i, fun _ _ h => p.injective (Subtype.ext h), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact (p i).property
  · intro hx
    exact mem_image.2 ⟨p.symm ⟨x, hx⟩, mem_univ _, by simp⟩

/-- Row 29 under the minimum-size condition in the final step of Theorem 2. -/
theorem no_adjacent_fives (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (hd : ∀ A ∈ F, 5 ≤ A.card) {A D : Finset ℕ} (ha : A ∈ F) (hd' : D ∈ F)
    (hA : A.card = 5) (hD : D.card = 5) (hu : (A ∪ D).card = 6) : False := by
  have hi : (A ∩ D).card = 4 := by have := card_union_add_card_inter A D; omega
  obtain ⟨a, h1⟩ := card_eq_one.mp (show (A \ D).card = 1 by rw [card_sdiff, inter_comm]; omega)
  obtain ⟨b, h2⟩ := card_eq_one.mp (show (D \ A).card = 1 by
    rw [card_sdiff]; omega)
  obtain ⟨p, -, hp⟩ := enumerate hi
  let e : Fin 6 → ℕ := ![p 0, p 1, p 2, p 3, a, b]
  let I : Finset (Fin 6) := {0, 1, 2, 3}
  have hI : I.image e = A ∩ D := by
    rw [← hp, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp [I, e]
  have hia : (insert 4 I).image e = A := by
    rw [image_insert, hI, show e 4 = a by rfl]
    ext x
    have h := Finset.ext_iff.mp h1 x
    simp only [mem_sdiff, mem_singleton] at h
    simp only [mem_insert, mem_inter]
    tauto
  have hid : (insert 5 I).image e = D := by
    rw [image_insert, hI, show e 5 = b by rfl]
    ext x
    have h := Finset.ext_iff.mp h2 x
    simp only [mem_sdiff, mem_singleton] at h
    simp only [mem_insert, mem_inter]
    tauto
  have hs : univ.image e = A ∪ D := by
    rw [show univ = insert 4 I ∪ insert 5 I by decide, image_union, hia, hid]
  have he : Function.Injective e := by
    have hin := (card_image_iff.mp (show (univ.image e).card = univ.card by
      rw [hs, hu, card_univ, Fintype.card_fin]))
    exact fun i j h => hin (mem_univ i) (mem_univ j) h
  have hm : univ.image e ∈ F := hs.symm ▸ hc.closed _ ha _ hd'
  refine Row.exclude valid29 hc h12 he hm (by decide) ?_ (row29_bound hd)
  intro x hx
  change x ∈ [31, 47, 63] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact gen he (insert 4 I) (hia.symm ▸ ha) (by decide)
  · exact gen he (insert 5 I) (hid.symm ▸ hd') (by decide)
  · exact gen he univ hm (by decide)

private def singles : List ℕ := [1, 2, 4, 8, 16]

private theorem four_base :
    singles.all (fun a => row33.check 4 5 (singles.filter (· != a))) = true := rfl

private theorem row33_four (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (hd : ∀ A ∈ F, 5 ≤ A.card) {B : Finset ℕ} (c : row33.Cube F 4 B) :
    (row33.target 4 : ℤ) ≤ row33.share 4 B := by
  have hsize : ∀ x ∈ singles, row33.size x = 1 := by decide
  have hor : ∀ x ∈ singles, ∀ y ∈ singles, x ≠ y → row33.size (Nat.lor x y) = 2 := by
    decide
  have unique : ∀ x ∈ singles, ∀ y ∈ singles, x ∈ B → y ∈ B → x = y := by
    obtain ⟨f, -, hf, hun⟩ := c.realization
    intro x hx y hy hxB hyB
    by_contra hne
    apply no_adjacent_fives hc h12 hd (hf x hxB).1 (hf y hyB).1
    · rw [(hf x hxB).2, hsize x hx]
    · rw [(hf y hyB).2, hsize y hy]
    · rw [hun x hxB y hyB, (hf _ (c.unions x hxB y hyB)).2, hor _ hx _ hy hne]
  obtain ⟨a, ha, only⟩ : ∃ a ∈ singles, ∀ x ∈ singles, x ∈ B → x = a := by
    by_cases hm : ∃ a ∈ singles, a ∈ B
    · obtain ⟨a, ha, hB⟩ := hm
      exact ⟨a, ha, fun x hx hxB => unique x hx a ha hxB hB⟩
    · exact ⟨1, by decide, fun x hx hxB => (hm ⟨x, hx, hxB⟩).elim⟩
  refine c.lower valid33 hd (List.all_eq_true.mp four_base a ha) ?_ (by simp)
  intro x hx hxB
  obtain ⟨hx, hxa⟩ := List.mem_filter.mp hx
  simp [only x hx hxB] at hxa

private theorem test33_0 : row33.check 0 5 = true := rfl
private theorem test33_1 : row33.check 1 5 = true := rfl
private theorem test33_2 : row33.check 2 5 = true := rfl
private theorem test33_3 : row33.check 3 5 = true := rfl
private theorem test33_5 : row33.check 5 5 = true := rfl
private theorem test33_6 : row33.check 6 5 = true := rfl
private theorem test33_7 : row33.check 7 5 = true := rfl

private theorem row33_bound (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (hd : ∀ A ∈ F, 5 ≤ A.card)
    (k : ℕ) (hk : k ≤ 12 - row33.m) (B : Finset ℕ) (c : row33.Cube F k B) :
    (row33.target k : ℤ) ≤ row33.share k B := by
  change k ≤ 7 at hk
  interval_cases k
  · exact c.simple valid33 hd test33_0
  · exact c.simple valid33 hd test33_1
  · exact c.simple valid33 hd test33_2
  · exact c.simple valid33 hd test33_3
  · exact row33_four hc h12 hd c
  · exact c.simple valid33 hd test33_5
  · exact c.simple valid33 hd test33_6
  · exact c.simple valid33 hd test33_7

/-- A counterexample on twelve points must contain a triple or a quadruple.
There is no restriction on its height or its number of members. -/
theorem small_member (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    ∃ A ∈ F, A.card = 3 ∨ A.card = 4 := by
  by_contra hno
  have hd : ∀ A ∈ F, 5 ≤ A.card := by
    intro A ha
    have := hc.three_le_card ha
    by_contra hn
    exact hno ⟨A, ha, by omega⟩
  by_cases h5 : ∃ A ∈ F, A.card = 5
  · obtain ⟨A, hA, h5⟩ := h5
    obtain ⟨e, he, hs⟩ := enumerate h5
    have hm : univ.image e ∈ F := hs.symm ▸ hA
    refine Row.exclude valid33 hc h12 he hm (by decide) ?_ (row33_bound hc h12 hd)
    intro x hx
    change x ∈ [31] at hx
    rw [List.mem_singleton] at hx
    exact gen he univ hm (by rw [hx]; decide)
  have hge : ∀ A ∈ F, 6 ≤ A.card := by
    intro A ha
    have := hd A ha
    have : A.card ≠ 5 := fun h => h5 ⟨A, ha, h⟩
    omega
  have hU := hc.closed.ground_mem hc.nonempty
  have hlt : ∑ _ ∈ F, (6 : ℕ) < ∑ A ∈ F, A.card := by
    exact sum_lt_sum hge ⟨ground F, hU, by omega⟩
  have hsum : ∑ A ∈ F, A.card = ∑ x ∈ ground F, freq F x := by
    calc
      _ = ∑ A ∈ F, ∑ x ∈ ground F, if x ∈ A then 1 else 0 := by
        refine sum_congr rfl fun A hA => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (subset_ground hA)]
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]
        simp [freq]
  have hle : ∑ x ∈ ground F, 2 * freq F x ≤ ∑ _ ∈ ground F, F.card :=
    sum_le_sum fun x _ => hc.noMajority x
  rw [← mul_sum, ← hsum, sum_const, smul_eq_mul, h12] at hle
  rw [sum_const, smul_eq_mul] at hlt
  omega

end FranklHeightSix.VZ
