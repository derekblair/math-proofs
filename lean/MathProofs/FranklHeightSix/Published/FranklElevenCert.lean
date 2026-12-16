import MathProofs.FranklHeightSix.Published.FCFive

/-!
# Kernel-verified hypercube certificates for Bošnjak–Marković (2008, Section 3)

Provides pure kernel-`rfl` `checkSSN` lower bounds on `S`-hypercube slices (`|S| ≤ 5`) for
Lemmas 3.1, 3.2, 3.4, 3.5, 3.7, 3.9, 3.10, 3.11 and Theorem 3.1 of Bošnjak & Marković (2008).
Every certificate runs in at most 523 search nodes under default heartbeats.
-/

namespace FranklHeightSix

namespace BM11Cert

open Finset Poonen VaughanCert

/-! ### 1. General forbidden-mask and bit-count helpers -/

/-- Build a forbidden bitmask from a list of forbidden code values. -/
def forbMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft 1 x) (forbMask xs)

theorem testBit_forbMask {xs : List ℕ} {y : ℕ} (h : ∀ x ∈ xs, y ≠ x) :
    (forbMask xs).testBit y = false := by
  induction xs with
  | nil => exact Nat.zero_testBit y
  | cons x xs ih =>
    unfold forbMask
    change ((1 <<< x) ||| forbMask xs).testBit y = false
    rw [Nat.testBit_or]
    have h1 : (1 <<< x).testBit y = false := testBit_forb1 (h x (List.mem_cons_self ..))
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem x hz)
    rw [h1, h2]; rfl

/-- Weighted popcount on 3 bits. -/
@[inline] def wt3 (w0 w1 w2 x : ℕ) : ℕ :=
  (x % 2) * w0 + ((x / 2) % 2) * w1 + ((x / 4) % 2) * w2

theorem sum_fin_eq_wt3 (w0 w1 w2 : ℕ) (s : Finset (Fin 3)) :
    wt3 w0 w1 w2 (encFin s) = ∑ i ∈ s, (![w0, w1, w2] : Fin 3 → ℕ) i := by
  have hsum : ∑ i ∈ s, (![w0, w1, w2] : Fin 3 → ℕ) i =
      ∑ i : Fin 3, if i ∈ s then (![w0, w1, w2] : Fin 3 → ℕ) i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp
  rw [hsum, Fin.sum_univ_three]
  unfold wt3
  have h0 := Vaughan.bit_mul_encFin s (0 : Fin 3) w0
  have h1 := Vaughan.bit_mul_encFin s (1 : Fin 3) w1
  have h2 := Vaughan.bit_mul_encFin s (2 : Fin 3) w2
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
    Fin.val_two, Nat.reducePow] at h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- Common sorted code orderings. -/
def ord_unif3 : List ℕ := [0, 1, 2, 4, 3, 5, 6, 7]
def ord_unif4 : List ℕ := [0, 1, 2, 4, 8, 3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15]
def ord_unif5 : List ℕ :=
  [0, 1, 2, 4, 8, 16, 3, 5, 6, 9, 10, 12, 17, 18, 20, 24,
   7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 15, 23, 27, 29, 30, 31]

theorem hord_unif3 : ∀ x < 8, x ∈ ord_unif3 := fun x hx => by
  have : ∀ i : Fin 8, i.val ∈ ord_unif3 := by decide
  exact this ⟨x, hx⟩

theorem hord_unif4 : ∀ x < 16, x ∈ ord_unif4 := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_unif4 := by decide
  exact this ⟨x, hx⟩

theorem hord_unif5 : ∀ x < 32, x ∈ ord_unif5 := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_unif5 := by decide
  exact this ⟨x, hx⟩

/-- Helper: if at most 2 of `{1, 2, 4, 8}` lie in `B`, some pair in `pairs4` avoids `B`. -/
def pairs4 : List (List ℕ) :=
  [[1, 2], [1, 4], [1, 8], [2, 4], [2, 8], [4, 8]]

theorem exists_pair4_disj {B : Finset ℕ}
    (h : (({1, 2, 4, 8} : Finset ℕ).filter (· ∈ B)).card ≤ 2) :
    ∃ p ∈ pairs4, ∀ x ∈ p, x ∉ B := by
  by_contra hno; push Not at hno
  have hmem : ∀ a b, [a, b] ∈ pairs4 → a ∈ B ∨ b ∈ B := fun a b hp => by
    obtain ⟨x, hx, hxB⟩ := hno [a, b] hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> [exact Or.inl hxB; exact Or.inr hxB]
  have h12 := hmem 1 2 (by simp [pairs4])
  have h14 := hmem 1 4 (by simp [pairs4])
  have h18 := hmem 1 8 (by simp [pairs4])
  have h24 := hmem 2 4 (by simp [pairs4])
  have h28 := hmem 2 8 (by simp [pairs4])
  have h48 := hmem 4 8 (by simp [pairs4])
  by_cases b1 : 1 ∈ B <;> by_cases b2 : 2 ∈ B <;> by_cases b4 : 4 ∈ B <;> by_cases b8 : 8 ∈ B
  all_goals try (simp [b1, b2, b4, b8] at h12 h14 h18 h24 h28 h48)
  all_goals
    have hge : 3 ≤ (({1, 2, 4, 8} : Finset ℕ).filter (· ∈ B)).card := by
      simp [filter_insert, filter_singleton, b1, b2, b4, b8]
    omega

private theorem two_le_filter_of_mem (S : Finset ℕ) {B : Finset ℕ} {a b : ℕ} (hab : a ≠ b)
    (haS : a ∈ S) (hbS : b ∈ S) (haB : a ∈ B) (hbB : b ∈ B) :
    2 ≤ (S.filter (· ∈ B)).card := by
  have hsub : ({a, b} : Finset ℕ) ⊆ S.filter (· ∈ B) := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact mem_filter.2 ⟨by assumption, by assumption⟩
  exact le_trans (by rw [card_pair hab]) (card_le_card hsub)

/-- Helper: if at most 1 of `{1, 2, 4, 8, 16}` lies in `B`, some 4-tuple in `quads5` avoids `B`. -/
def quads5 : List (List ℕ) :=
  [[2, 4, 8, 16], [1, 4, 8, 16], [1, 2, 8, 16], [1, 2, 4, 16], [1, 2, 4, 8]]

theorem exists_quad5_disj {B : Finset ℕ}
    (h : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 1) :
    ∃ q ∈ quads5, ∀ x ∈ q, x ∉ B := by
  have h2 := fun {a b} hab haS hbS haB hbB =>
    two_le_filter_of_mem {1, 2, 4, 8, 16} (B := B) (a := a) (b := b) hab haS hbS haB hbB
  by_cases b1 : 1 ∈ B
  · refine ⟨[2, 4, 8, 16], by simp [quads5], fun x hx hxB => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact absurd (h2 (by omega) (by simp) (by simp) b1 hxB) (by omega)
  · by_cases b2 : 2 ∈ B
    · refine ⟨[1, 4, 8, 16], by simp [quads5], fun x hx hxB => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact b1 hxB
      all_goals exact absurd (h2 (by omega) (by simp) (by simp) b2 hxB) (by omega)
    · by_cases b4 : 4 ∈ B
      · refine ⟨[1, 2, 8, 16], by simp [quads5], fun x hx hxB => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact b1 hxB
        · exact b2 hxB
        all_goals exact absurd (h2 (by omega) (by simp) (by simp) b4 hxB) (by omega)
      · by_cases b8 : 8 ∈ B
        · refine ⟨[1, 2, 4, 16], by simp [quads5], fun x hx hxB => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact b1 hxB
          · exact b2 hxB
          · exact b4 hxB
          · exact absurd (h2 (by omega) (by simp) (by simp) b8 hxB) (by omega)
        · refine ⟨[1, 2, 4, 8], by simp [quads5], fun x hx hxB => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> contradiction

/-- Helper: if at most 2 of `{1, 2, 4, 8, 16}` lie in `B`, some triple in `triples5` avoids `B`. -/
def triples5 : List (List ℕ) :=
  [[1, 2, 4], [1, 2, 8], [1, 2, 16], [1, 4, 8], [1, 4, 16],
   [1, 8, 16], [2, 4, 8], [2, 4, 16], [2, 8, 16], [4, 8, 16]]

theorem exists_triple5_disj {B : Finset ℕ}
    (h : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 2) :
    ∃ t ∈ triples5, ∀ x ∈ t, x ∉ B := by
  by_contra hno; push Not at hno
  have hmem : ∀ a b c, [a, b, c] ∈ triples5 → a ∈ B ∨ b ∈ B ∨ c ∈ B := fun a b c ht => by
    obtain ⟨x, hx, hxB⟩ := hno [a, b, c] ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl hxB
    · exact Or.inr (Or.inl hxB)
    · exact Or.inr (Or.inr hxB)
  have h1 := hmem 1 2 4 (by simp [triples5])
  have h2 := hmem 1 2 8 (by simp [triples5])
  have h3 := hmem 1 2 16 (by simp [triples5])
  have h4 := hmem 1 4 8 (by simp [triples5])
  have h5 := hmem 1 4 16 (by simp [triples5])
  have h6 := hmem 1 8 16 (by simp [triples5])
  have h7 := hmem 2 4 8 (by simp [triples5])
  have h8 := hmem 2 4 16 (by simp [triples5])
  have h9 := hmem 2 8 16 (by simp [triples5])
  have h10 := hmem 4 8 16 (by simp [triples5])
  by_cases b1 : 1 ∈ B <;> by_cases b2 : 2 ∈ B <;> by_cases b4 : 4 ∈ B <;>
    by_cases b8 : 8 ∈ B <;> by_cases b16 : 16 ∈ B
  all_goals try (simp [b1, b2, b4, b8, b16] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  all_goals
    have hge : 3 ≤ (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card := by
      simp [filter_insert, filter_singleton, b1, b2, b4, b8, b16]
    omega

private theorem mem_top_of_closed {m : ℕ} {B : Finset ℕ}
    (hlor : ∀ x < 2 ^ m, Nat.lor x (2 ^ m - 1) = 2 ^ m - 1)
    (hBlt : ∀ x ∈ B, x < 2 ^ m) (hBne : B.Nonempty)
    (htop : ∀ x ∈ B, Nat.lor x (2 ^ m - 1) ∈ B) : 2 ^ m - 1 ∈ B := by
  obtain ⟨x, hx⟩ := hBne
  have := htop x hx
  rwa [hlor x (hBlt x hx)] at this

private theorem lor_7 {x : ℕ} (hx : x < 8) : Nat.lor x 7 = 7 :=
  (by decide : ∀ i : Fin 8, Nat.lor i.val 7 = 7) ⟨x, hx⟩

private theorem lor_15 {x : ℕ} (hx : x < 16) : Nat.lor x 15 = 15 :=
  (by decide : ∀ i : Fin 16, Nat.lor i.val 15 = 15) ⟨x, hx⟩

private theorem lor_31 {x : ℕ} (hx : x < 32) : Nat.lor x 31 = 31 :=
  (by decide : ∀ i : Fin 32, Nat.lor i.val 31 = 31) ⟨x, hx⟩

/-! ### 2. Lemma 3.1 certificates (`{abc, abd}`, `m = 4`, `w = [8, 8, 6, 6]`, `W = 35`) -/

def A_l31 : List ℕ := [7, 11, 15]
def ord_l31 : List ℕ := [0, 4, 8, 1, 2, 12, 5, 6, 9, 10, 3, 13, 14, 7, 11, 15]
def wt2_l31 (x : ℕ) : ℕ := 2 * wt4 8 8 6 6 x

private theorem huc_l31 : ∀ a ∈ A_l31, ∀ b ∈ A_l31, Nat.lor a b ∈ A_l31 := by decide
private theorem hord_l31 : ∀ x < 16, x ∈ ord_l31 := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_l31 := by decide
  exact this ⟨x, hx⟩

private theorem cert_l31_k1 :
    checkSSN A_l31 (shPos wt2_l31 33) (shNeg wt2_l31 33) [] (forbMask [0, 1, 2, 4, 8]) 0 0
      (mkNegF (shNeg wt2_l31 33) (forbMask [0, 1, 2, 4, 8]) ord_l31) = true := rfl
private theorem cert_l31_k2 :
    pairs4.all (fun p =>
      checkSSN A_l31 (shPos wt2_l31 31) (shNeg wt2_l31 31) [] (forbMask (0 :: p)) 0 0
        (mkNegF (shNeg wt2_l31 31) (forbMask (0 :: p)) ord_l31)) = true := rfl
private theorem cert_l31_k3_no0 :
    checkSSN A_l31 (shPos wt2_l31 29) (shNeg wt2_l31 29) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt2_l31 29) (forbMask [0]) ord_l31) = true := rfl
private theorem cert_l31_k3_in0 :
    checkSSN A_l31 (shPos wt2_l31 29) (shNeg wt2_l31 29) [0] 0 0 16
      (mkNegF (shNeg wt2_l31 29) 0 ord_l31) = true := rfl
private theorem cert_l31_k4 :
    checkSSN A_l31 (shPos wt2_l31 27) (shNeg wt2_l31 27) [] 0 0 0
      (mkNegF (shNeg wt2_l31 27) 0 ord_l31) = true := rfl
private theorem cert_l31_k5_in0 :
    checkSSN A_l31 (shPos wt2_l31 25) (shNeg wt2_l31 25) [0] 0 17 0
      (mkNegF (shNeg wt2_l31 25) 0 ord_l31) = true := rfl
private theorem cert_l31_k5_no0 :
    checkSSN A_l31 (shPos wt2_l31 25) (shNeg wt2_l31 25) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt2_l31 25) (forbMask [0]) ord_l31) = true := rfl
private theorem cert_l31_k6_in0 :
    checkSSN A_l31 (shPos wt2_l31 23) (shNeg wt2_l31 23) [0] 0 31 0
      (mkNegF (shNeg wt2_l31 23) 0 ord_l31) = true := rfl
private theorem cert_l31_k6_no0 :
    checkSSN A_l31 (shPos wt2_l31 23) (shNeg wt2_l31 23) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt2_l31 23) (forbMask [0]) ord_l31) = true := rfl
private theorem cert_l31_k7_in0 :
    checkSSN A_l31 (shPos wt2_l31 21) (shNeg wt2_l31 21) [0] 0 45 0
      (mkNegF (shNeg wt2_l31 21) 0 ord_l31) = true := rfl
private theorem cert_l31_k7_no0 :
    checkSSN A_l31 (shPos wt2_l31 21) (shNeg wt2_l31 21) [15] (forbMask [0]) 35 0
      (mkNegF (shNeg wt2_l31 21) (forbMask [0]) ord_l31) = true := rfl

private theorem closed_l31 {B : Finset ℕ}
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l31, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l31, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h7 x hx
  · exact h11 x hx
  · exact closed_with_lor h7 h11 x hx

theorem l31_k1 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B)
    (hforb : ∀ y ∈ [0, 1, 2, 4, 8], y ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 33) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k1
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => hforb y hy (hxy ▸ hx))
  simpa using h

theorem l31_k2 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B)
    (hn0 : 0 ∉ B) (hp1 : (({1, 2, 4, 8} : Finset ℕ).filter (· ∈ B)).card ≤ 2) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 31) := by
  obtain ⟨p, hp, hdisj⟩ := exists_pair4_disj hp1
  have hchk := List.all_eq_true.1 cert_l31_k2 p hp
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 hchk
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by
      rcases List.mem_cons.1 hy with rfl | hyp
      · exact hn0 (hxy ▸ hx)
      · exact hdisj y hyp (hxy ▸ hx))
  simpa using h

theorem l31_k3_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 29) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k3_no0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l31_k3_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (h0 : 0 ∈ B) :
    -16 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 29) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k3_in0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l31_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 27) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k4
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l31_k5_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (h0 : 0 ∈ B) :
    17 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 25) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k5_in0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l31_k5_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 25) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k5_no0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l31_k6_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (h0 : 0 ∈ B) :
    31 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 23) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k6_in0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l31_k6_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 23) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k6_no0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l31_k7_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (h0 : 0 ∈ B) :
    45 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 21) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k7_in0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l31_k7_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B) (hn0 : 0 ∉ B) :
    35 ≤ ∑ x ∈ B, ((wt2_l31 x : ℤ) - 21) := by
  have h15 : 15 ∈ B := mem_top_of_closed (m := 4) (fun _ => lor_15) hBlt hBne
    (closed_with_lor h7 h11)
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l31 hord_l31 cert_l31_k7_no0
    hBlt hBne hBuc (closed_l31 h7 h11) (fun y hy => by simp at hy; rwa [hy])
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

/-! ### 3. Lemma 3.2 certificates (`{abcd, abce, abde}`, `m = 5`, `w = [4,4,4,4,4]`, `W = 26`) -/

def A_l32 : List ℕ := [15, 23, 27, 31]
def wt_l32 (x : ℕ) : ℕ := wt5 4 4 4 4 4 x

private theorem huc_l32 : ∀ a ∈ A_l32, ∀ b ∈ A_l32, Nat.lor a b ∈ A_l32 := by decide

private theorem cert_l32_k2 :
    quads5.all (fun q =>
      checkSSN A_l32 (shPos wt_l32 11) (shNeg wt_l32 11) [] (forbMask (0 :: q)) 0 0
        (mkNegF (shNeg wt_l32 11) (forbMask (0 :: q)) ord_unif5)) = true := rfl
private theorem cert_l32_k3_no0 :
    checkSSN A_l32 (shPos wt_l32 10) (shNeg wt_l32 10) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt_l32 10) (forbMask [0]) ord_unif5) = true := rfl
private theorem cert_l32_k3_in0 :
    checkSSN A_l32 (shPos wt_l32 10) (shNeg wt_l32 10) [0] 0 0 10
      (mkNegF (shNeg wt_l32 10) 0 ord_unif5) = true := rfl
private theorem cert_l32_k4 :
    checkSSN A_l32 (shPos wt_l32 9) (shNeg wt_l32 9) [] 0 0 0
      (mkNegF (shNeg wt_l32 9) 0 ord_unif5) = true := rfl
private theorem cert_l32_k5_in0 :
    checkSSN A_l32 (shPos wt_l32 8) (shNeg wt_l32 8) [0] 0 20 0
      (mkNegF (shNeg wt_l32 8) 0 ord_unif5) = true := rfl
private theorem cert_l32_k5_no0 :
    checkSSN A_l32 (shPos wt_l32 8) (shNeg wt_l32 8) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt_l32 8) (forbMask [0]) ord_unif5) = true := rfl
private theorem cert_l32_k6_in0 :
    checkSSN A_l32 (shPos wt_l32 7) (shNeg wt_l32 7) [0] 0 28 0
      (mkNegF (shNeg wt_l32 7) 0 ord_unif5) = true := rfl
private theorem cert_l32_k6_no0 :
    checkSSN A_l32 (shPos wt_l32 7) (shNeg wt_l32 7) [31] (forbMask [0]) 13 0
      (mkNegF (shNeg wt_l32 7) (forbMask [0]) ord_unif5) = true := rfl

private theorem closed_l32 {B : Finset ℕ}
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l32, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l32, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact h15 x hx
  · exact h23 x hx
  · exact h27 x hx
  · exact closed_with_lor h15 h23 x hx

theorem l32_k2 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B)
    (hn0 : 0 ∉ B) (hp1 : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 1) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 11) := by
  obtain ⟨q, hq, hdisj⟩ := exists_quad5_disj hp1
  have hchk := List.all_eq_true.1 cert_l32_k2 q hq
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 hchk
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by
      rcases List.mem_cons.1 hy with rfl | hyq
      · exact hn0 (hxy ▸ hx)
      · exact hdisj y hyq (hxy ▸ hx))
  simpa using h

theorem l32_k3_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 10) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k3_no0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l32_k3_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (h0 : 0 ∈ B) :
    -10 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 10) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k3_in0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l32_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 9) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k4
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun _ h => by simp at h)
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l32_k5_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (h0 : 0 ∈ B) :
    20 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 8) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k5_in0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l32_k5_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 8) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k5_no0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l32_k6_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (h0 : 0 ∈ B) :
    28 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 7) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k6_in0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l32_k6_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h27 : ∀ x ∈ B, Nat.lor x 27 ∈ B) (hn0 : 0 ∉ B) :
    13 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 7) := by
  have h31 : 31 ∈ B := mem_top_of_closed (m := 5) (fun _ => lor_31) hBlt hBne
    (closed_with_lor h15 h23)
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l32 hord_unif5 cert_l32_k6_no0
    hBlt hBne hBuc (closed_l32 h15 h23 h27) (fun y hy => by simp at hy; rwa [hy])
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

/-! ### 4. Lemma 3.4 certificates (`{abcd, abce}`, `m = 5`, `w = [4,4,4,4,4]`, `W = 26`) -/

def A_l34 : List ℕ := [15, 23, 31]

private theorem huc_l34 : ∀ a ∈ A_l34, ∀ b ∈ A_l34, Nat.lor a b ∈ A_l34 := by decide

private theorem cert_l34_k3_no0 :
    triples5.all (fun t =>
      checkSSN A_l34 (shPos wt_l32 10) (shNeg wt_l32 10) [] (forbMask (0 :: t)) 0 0
        (mkNegF (shNeg wt_l32 10) (forbMask (0 :: t)) ord_unif5)) = true := rfl
private theorem cert_l34_k3_in0 :
    triples5.all (fun t =>
      checkSSN A_l34 (shPos wt_l32 10) (shNeg wt_l32 10) [0] (forbMask t) 0 4
        (mkNegF (shNeg wt_l32 10) (forbMask t) ord_unif5)) = true := rfl
private theorem cert_l34_k4 :
    checkSSN A_l34 (shPos wt_l32 9) (shNeg wt_l32 9) [] 0 0 0
      (mkNegF (shNeg wt_l32 9) 0 ord_unif5) = true := rfl
private theorem cert_l34_k5 :
    checkSSN A_l34 (shPos wt_l32 8) (shNeg wt_l32 8) [] 0 0 0
      (mkNegF (shNeg wt_l32 8) 0 ord_unif5) = true := rfl
private theorem cert_l34_k6_no0 :
    checkSSN A_l34 (shPos wt_l32 7) (shNeg wt_l32 7) [31] (forbMask [0]) 13 0
      (mkNegF (shNeg wt_l32 7) (forbMask [0]) ord_unif5) = true := rfl
private theorem cert_l34_k6_in0 :
    checkSSN A_l34 (shPos wt_l32 7) (shNeg wt_l32 7) [0] 0 19 0
      (mkNegF (shNeg wt_l32 7) 0 ord_unif5) = true := rfl

private theorem closed_l34 {B : Finset ℕ}
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l34, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l34, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h15 x hx
  · exact h23 x hx
  · exact closed_with_lor h15 h23 x hx

theorem l34_k3_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (hn0 : 0 ∉ B) (hp1 : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 2) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 10) := by
  obtain ⟨t, ht, hdisj⟩ := exists_triple5_disj hp1
  have hchk := List.all_eq_true.1 cert_l34_k3_no0 t ht
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 hchk
    hBlt hBne hBuc (closed_l34 h15 h23) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by
      rcases List.mem_cons.1 hy with rfl | hyt
      · exact hn0 (hxy ▸ hx)
      · exact hdisj y hyt (hxy ▸ hx))
  simpa using h

theorem l34_k3_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B)
    (h0 : 0 ∈ B) (hp1 : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 2) :
    -4 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 10) := by
  obtain ⟨t, ht, hdisj⟩ := exists_triple5_disj hp1
  have hchk := List.all_eq_true.1 cert_l34_k3_in0 t ht
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 hchk
    hBlt hBne hBuc (closed_l34 h15 h23) (fun y hy => by simp at hy; rwa [hy])
    (fun x hx => testBit_forbMask fun y hy hxy => hdisj y hy (hxy ▸ hx))
  simpa using h

theorem l34_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 9) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 cert_l34_k4
    hBlt hBne hBuc (closed_l34 h15 h23) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l34_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 8) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 cert_l34_k5
    hBlt hBne hBuc (closed_l34 h15 h23) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l34_k6_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B) (hn0 : 0 ∉ B) :
    13 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 7) := by
  have h31 : 31 ∈ B := mem_top_of_closed (m := 5) (fun _ => lor_31) hBlt hBne
    (closed_with_lor h15 h23)
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 cert_l34_k6_no0
    hBlt hBne hBuc (closed_l34 h15 h23) (fun y hy => by simp at hy; rwa [hy])
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l34_k6_in0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h23 : ∀ x ∈ B, Nat.lor x 23 ∈ B) (h0 : 0 ∈ B) :
    19 ≤ ∑ x ∈ B, ((wt_l32 x : ℤ) - 7) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l34 hord_unif5 cert_l34_k6_in0
    hBlt hBne hBuc (closed_l34 h15 h23) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-! ### 5. Lemma 3.5 certificates (`{abc, ade}`, `m = 5`, `w = [8,4,4,4,4]`, `W = 30`) -/

def A_l35 : List ℕ := [7, 25, 31]
def ord_l35 : List ℕ :=
  [0, 2, 4, 8, 16, 1, 6, 10, 12, 18, 20, 24, 3, 5, 9, 14,
   17, 22, 26, 28, 7, 11, 13, 19, 21, 25, 30, 15, 23, 27, 29, 31]
def wt_l35 (x : ℕ) : ℕ := wt5 8 4 4 4 4 x

private theorem huc_l35 : ∀ a ∈ A_l35, ∀ b ∈ A_l35, Nat.lor a b ∈ A_l35 := by decide
private theorem hord_l35 : ∀ x < 32, x ∈ ord_l35 := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_l35 := by decide
  exact this ⟨x, hx⟩

private theorem cert_l35_k3 :
    quads5.all (fun q =>
      checkSSN A_l35 (shPos wt_l35 12) (shNeg wt_l35 12) [] (forbMask q) 0 0
        (mkNegF (shNeg wt_l35 12) (forbMask q) ord_l35)) = true := rfl
private theorem cert_l35_k4 :
    checkSSN A_l35 (shPos wt_l35 11) (shNeg wt_l35 11) [] 0 0 0
      (mkNegF (shNeg wt_l35 11) 0 ord_l35) = true := rfl
private theorem cert_l35_k5 :
    checkSSN A_l35 (shPos wt_l35 10) (shNeg wt_l35 10) [] 0 0 0
      (mkNegF (shNeg wt_l35 10) 0 ord_l35) = true := rfl
private theorem cert_l35_k6 :
    checkSSN A_l35 (shPos wt_l35 9) (shNeg wt_l35 9) [31] 0 4 0
      (mkNegF (shNeg wt_l35 9) 0 ord_l35) = true := rfl

private theorem closed_l35 {B : Finset ℕ}
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l35, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l35, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h7 x hx
  · exact h25 x hx
  · exact closed_with_lor h7 h25 x hx

theorem l35_k3 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B)
    (hp1 : (({1, 2, 4, 8, 16} : Finset ℕ).filter (· ∈ B)).card ≤ 1) :
    0 ≤ ∑ x ∈ B, ((wt_l35 x : ℤ) - 12) := by
  obtain ⟨q, hq, hdisj⟩ := exists_quad5_disj hp1
  have hchk := List.all_eq_true.1 cert_l35_k3 q hq
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l35 hord_l35 hchk
    hBlt hBne hBuc (closed_l35 h7 h25) (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => hdisj y hy (hxy ▸ hx))
  simpa using h

theorem l35_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l35 x : ℤ) - 11) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l35 hord_l35 cert_l35_k4
    hBlt hBne hBuc (closed_l35 h7 h25) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l35_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l35 x : ℤ) - 10) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l35 hord_l35 cert_l35_k5
    hBlt hBne hBuc (closed_l35 h7 h25) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l35_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B) :
    4 ≤ ∑ x ∈ B, ((wt_l35 x : ℤ) - 9) := by
  have h31 : 31 ∈ B := mem_top_of_closed (m := 5) (fun _ => lor_31) hBlt hBne
    (closed_with_lor h7 h25)
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l35 hord_l35 cert_l35_k6
    hBlt hBne hBuc (closed_l35 h7 h25) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-! ### 6. Lemmas 3.7, 3.9, 3.10, 3.11 and Theorem 3.1 certificates -/

def A_l37 : List ℕ := [7, 15]
def ord_l37 : List ℕ := [0, 8, 1, 2, 4, 9, 10, 12, 3, 5, 6, 11, 13, 14, 7, 15]
def wt_l37 (x : ℕ) : ℕ := wt4 3 3 3 2 x

private theorem huc_l37 : ∀ a ∈ A_l37, ∀ b ∈ A_l37, Nat.lor a b ∈ A_l37 := by decide
private theorem hord_l37 : ∀ x < 16, x ∈ ord_l37 := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_l37 := by decide
  exact this ⟨x, hx⟩

private theorem cert_l37_k4 :
    checkSSN A_l37 (shPos wt_l37 5) (shNeg wt_l37 5) [] 0 0 0
      (mkNegF (shNeg wt_l37 5) 0 ord_l37) = true := rfl
private theorem cert_l37_k5 :
    checkSSN A_l37 (shPos wt_l37 4) (shNeg wt_l37 4) [] 0 0 0
      (mkNegF (shNeg wt_l37 4) 0 ord_l37) = true := rfl
private theorem cert_l37_k6 :
    checkSSN A_l37 (shPos wt_l37 3) (shNeg wt_l37 3) [] 0 0 0
      (mkNegF (shNeg wt_l37 3) 0 ord_l37) = true := rfl
private theorem cert_l37_k7 :
    checkSSN A_l37 (shPos wt_l37 2) (shNeg wt_l37 2) [15] 0 7 0
      (mkNegF (shNeg wt_l37 2) 0 ord_l37) = true := rfl

private theorem closed_l37 {B : Finset ℕ}
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l37, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l37, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> [exact h7 x hx; exact h15 x hx]

theorem l37_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l37 x : ℤ) - 5) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l37 hord_l37 cert_l37_k4
    hBlt hBne hBuc (closed_l37 h7 h15) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l37_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l37 x : ℤ) - 4) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l37 hord_l37 cert_l37_k5
    hBlt hBne hBuc (closed_l37 h7 h15) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l37_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l37 x : ℤ) - 3) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l37 hord_l37 cert_l37_k6
    hBlt hBne hBuc (closed_l37 h7 h15) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l37_k7 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    7 ≤ ∑ x ∈ B, ((wt_l37 x : ℤ) - 2) := by
  have h15m : 15 ∈ B := mem_top_of_closed (m := 4) (fun _ => lor_15) hBlt hBne h15
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l37 hord_l37 cert_l37_k7
    hBlt hBne hBuc (closed_l37 h7 h15) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

def A_l39 : List ℕ := [7]
def wt_l39 (x : ℕ) : ℕ := wt3 4 4 4 x

private theorem huc_l39 : ∀ a ∈ A_l39, ∀ b ∈ A_l39, Nat.lor a b ∈ A_l39 := by decide
private theorem cert_l39_k5 :
    checkSSN A_l39 (shPos wt_l39 5) (shNeg wt_l39 5) [] 0 0 0
      (mkNegF (shNeg wt_l39 5) 0 ord_unif3) = true := rfl
private theorem cert_l39_k6 :
    checkSSN A_l39 (shPos wt_l39 4) (shNeg wt_l39 4) [] 0 0 0
      (mkNegF (shNeg wt_l39 4) 0 ord_unif3) = true := rfl
private theorem cert_l39_k7 :
    checkSSN A_l39 (shPos wt_l39 3) (shNeg wt_l39 3) [] 0 0 0
      (mkNegF (shNeg wt_l39 3) 0 ord_unif3) = true := rfl
private theorem cert_l39_k8 :
    checkSSN A_l39 (shPos wt_l39 2) (shNeg wt_l39 2) [7] 0 8 0
      (mkNegF (shNeg wt_l39 2) 0 ord_unif3) = true := rfl

theorem l39_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 8) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l39 x : ℤ) - 5) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 3) huc_l39 hord_unif3 cert_l39_k5
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l39] at ha; rw [ha]; exact h7 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l39_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 8) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l39 x : ℤ) - 4) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 3) huc_l39 hord_unif3 cert_l39_k6
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l39] at ha; rw [ha]; exact h7 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l39_k7 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 8) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l39 x : ℤ) - 3) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 3) huc_l39 hord_unif3 cert_l39_k7
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l39] at ha; rw [ha]; exact h7 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l39_k8 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 8) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) :
    8 ≤ ∑ x ∈ B, ((wt_l39 x : ℤ) - 2) := by
  have h7m : 7 ∈ B := mem_top_of_closed (m := 3) (fun _ => lor_7) hBlt hBne h7
  have h := sum_wt_sub_ge_of_checkSSN (m := 3) huc_l39 hord_unif3 cert_l39_k8
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l39] at ha; rw [ha]; exact h7 x hx)
    (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
  simpa using h

def A_l310 : List ℕ := [15, 31]
def wt_l310 (x : ℕ) : ℕ := wt5 2 2 2 2 2 x

private theorem huc_l310 : ∀ a ∈ A_l310, ∀ b ∈ A_l310, Nat.lor a b ∈ A_l310 := by decide
private theorem cert_l310_k4 :
    checkSSN A_l310 (shPos wt_l310 4) (shNeg wt_l310 4) [] 0 0 0
      (mkNegF (shNeg wt_l310 4) 0 ord_unif5) = true := rfl
private theorem cert_l310_k5 :
    checkSSN A_l310 (shPos wt_l310 3) (shNeg wt_l310 3) [] 0 0 0
      (mkNegF (shNeg wt_l310 3) 0 ord_unif5) = true := rfl
private theorem cert_l310_k6 :
    checkSSN A_l310 (shPos wt_l310 2) (shNeg wt_l310 2) [31] 0 8 0
      (mkNegF (shNeg wt_l310 2) 0 ord_unif5) = true := rfl

private theorem closed_l310 {B : Finset ℕ}
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A_l310, Nat.lor x a ∈ B := by
  intro x hx a ha
  simp only [A_l310, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> [exact h15 x hx; exact h31 x hx]

theorem l310_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 4) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l310 hord_unif5 cert_l310_k4
    hBlt hBne hBuc (closed_l310 h15 h31) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l310_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 3) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l310 hord_unif5 cert_l310_k5
    hBlt hBne hBuc (closed_l310 h15 h31) (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l310_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    8 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 2) := by
  have h31m : 31 ∈ B := mem_top_of_closed (m := 5) (fun _ => lor_31) hBlt hBne h31
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_l310 hord_unif5 cert_l310_k6
    hBlt hBne hBuc (closed_l310 h15 h31) (fun y hy => by simp at hy; rwa [hy])
    (fun _ _ => Nat.zero_testBit _)
  simpa using h

def A_l311 : List ℕ := [15]
def wt_l311 (x : ℕ) : ℕ := wt4 5 5 5 5 x

private theorem huc_l311 : ∀ a ∈ A_l311, ∀ b ∈ A_l311, Nat.lor a b ∈ A_l311 := by decide
private theorem cert_l311_k4_no0 :
    checkSSN A_l311 (shPos wt_l311 9) (shNeg wt_l311 9) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt_l311 9) (forbMask [0]) ord_unif4) = true := rfl
private theorem cert_l311_k5 :
    checkSSN A_l311 (shPos wt_l311 7) (shNeg wt_l311 7) [] 0 0 0
      (mkNegF (shNeg wt_l311 7) 0 ord_unif4) = true := rfl
private theorem cert_l311_k6 :
    checkSSN A_l311 (shPos wt_l311 5) (shNeg wt_l311 5) [] 0 0 0
      (mkNegF (shNeg wt_l311 5) 0 ord_unif4) = true := rfl
private theorem cert_l311_k7 :
    checkSSN A_l311 (shPos wt_l311 3) (shNeg wt_l311 3) [15] 0 7 0
      (mkNegF (shNeg wt_l311 3) 0 ord_unif4) = true := rfl

theorem l311_k4_no0 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt_l311 x : ℤ) - 9) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l311 hord_unif4 cert_l311_k4_no0
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l311] at ha; rw [ha]; exact h15 x hx)
    (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem l311_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l311 x : ℤ) - 7) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l311 hord_unif4 cert_l311_k5
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l311] at ha; rw [ha]; exact h15 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l311_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l311 x : ℤ) - 5) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l311 hord_unif4 cert_l311_k6
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l311] at ha; rw [ha]; exact h15 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem l311_k7 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h15 : ∀ x ∈ B, Nat.lor x 15 ∈ B) :
    7 ≤ ∑ x ∈ B, ((wt_l311 x : ℤ) - 3) := by
  have h15m : 15 ∈ B := mem_top_of_closed (m := 4) (fun _ => lor_15) hBlt hBne h15
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_l311 hord_unif4 cert_l311_k7
    hBlt hBne hBuc (fun x hx a ha => by simp [A_l311] at ha; rw [ha]; exact h15 x hx)
    (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
  simpa using h

def A_thm31 : List ℕ := [31]

private theorem huc_thm31 : ∀ a ∈ A_thm31, ∀ b ∈ A_thm31, Nat.lor a b ∈ A_thm31 := by decide
private theorem cert_thm31_k3 :
    checkSSN A_thm31 (shPos wt_l310 5) (shNeg wt_l310 5) [] (forbMask [0, 1, 2, 4, 8, 16]) 0 0
      (mkNegF (shNeg wt_l310 5) (forbMask [0, 1, 2, 4, 8, 16]) ord_unif5) = true := rfl
private theorem cert_thm31_k4 :
    checkSSN A_thm31 (shPos wt_l310 4) (shNeg wt_l310 4) [] (forbMask [0]) 0 0
      (mkNegF (shNeg wt_l310 4) (forbMask [0]) ord_unif5) = true := rfl
private theorem cert_thm31_k5 :
    checkSSN A_thm31 (shPos wt_l310 3) (shNeg wt_l310 3) [] 0 0 0
      (mkNegF (shNeg wt_l310 3) 0 ord_unif5) = true := rfl
private theorem cert_thm31_k6 :
    checkSSN A_thm31 (shPos wt_l310 2) (shNeg wt_l310 2) [31] 0 6 0
      (mkNegF (shNeg wt_l310 2) 0 ord_unif5) = true := rfl

theorem thm31_k3 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B)
    (hforb : ∀ y ∈ [0, 1, 2, 4, 8, 16], y ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 5) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_thm31 hord_unif5 cert_thm31_k3
    hBlt hBne hBuc (fun x hx a ha => by simp [A_thm31] at ha; rw [ha]; exact h31 x hx)
    (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => hforb y hy (hxy ▸ hx))
  simpa using h

theorem thm31_k4 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) (hn0 : 0 ∉ B) :
    0 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 4) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_thm31 hord_unif5 cert_thm31_k4
    hBlt hBne hBuc (fun x hx a ha => by simp [A_thm31] at ha; rw [ha]; exact h31 x hx)
    (fun _ h => by simp at h)
    (fun x hx => testBit_forbMask fun y hy hxy => by simp at hy; exact hn0 (hy ▸ hxy ▸ hx))
  simpa using h

theorem thm31_k5 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 3) := by
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_thm31 hord_unif5 cert_thm31_k5
    hBlt hBne hBuc (fun x hx a ha => by simp [A_thm31] at ha; rw [ha]; exact h31 x hx)
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

theorem thm31_k6 {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B) (h31 : ∀ x ∈ B, Nat.lor x 31 ∈ B) :
    6 ≤ ∑ x ∈ B, ((wt_l310 x : ℤ) - 2) := by
  have h31m : 31 ∈ B := mem_top_of_closed (m := 5) (fun _ => lor_31) hBlt hBne h31
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_thm31 hord_unif5 cert_thm31_k6
    hBlt hBne hBuc (fun x hx a ha => by simp [A_thm31] at ha; rw [ha]; exact h31 x hx)
    (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
  simpa using h

end BM11Cert

end FranklHeightSix
