/-
Power contamination on the 2 × (2k+1) grid — Conjecture 2 of Mehiri–Nadji, arXiv:2509.12756v3.

Main results (namespace `PC2F`):
* `conj2_lower`  : every contaminating set of the 2 × (2k+1) grid has ≥ k+2 cells (all k);
* `conj2_exists` : for k ≥ 1 a contaminating set with exactly k+2 cells exists;
* `conj2_count`  : for k ≥ 1 the number of contaminating sets with k+2 cells is (k+1)(3k+2)2^(k-1).

Structure: `PC2` counts column words (transfer recursion + closed forms),
`PC2G` defines rules (a)–(h), the contamination closure (least closed superset) and proves the
two-row characterisation (Theorem A), `PC2F` bridges sets ↔ column words.
-/
import Mathlib

open Finset

noncomputable section
open Classical

namespace PC2

def W (a : Fin 4) : ℕ := if a = 0 then 0 else if a = 3 then 2 else 1

def wt : List (Fin 4) → ℕ
  | [] => 0
  | a :: l => W a + wt l

def lastNZ : List (Fin 4) → Prop
  | [] => False
  | [a] => a ≠ 0
  | _ :: b :: l => lastNZ (b :: l)

def noZZ : List (Fin 4) → Prop
  | a :: b :: l => ¬(a = 0 ∧ b = 0) ∧ noZZ (b :: l)
  | _ => True

def dp (a b : Fin 4) : Prop := (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)

def hasDP : List (Fin 4) → Prop
  | a :: b :: l => dp a b ∨ hasDP (b :: l)
  | _ => False

def seed (l : List (Fin 4)) : Prop := (3 : Fin 4) ∈ l ∨ hasDP l

def P (l : List (Fin 4)) (c : ℕ) (x : Fin 4) (s : Bool) : Prop :=
  lastNZ l ∧ noZZ l ∧ l.head? = some x ∧ (seed l ↔ s = true) ∧ wt l = c

def M (n c : ℕ) (x : Fin 4) (s : Bool) : ℕ :=
  (univ.filter (fun w : Fin n → Fin 4 => P (List.ofFn w) c x s)).card

theorem card_cons (n : ℕ) (Q : List (Fin 4) → Prop) :
    (univ.filter (fun w : Fin (n+1) → Fin 4 => Q (List.ofFn w))).card
      = ∑ a : Fin 4, (univ.filter (fun v : Fin n → Fin 4 => Q (a :: List.ofFn v))).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 4)).symm _ _ ?_
  intro w
  simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk, List.ofFn_succ]
  rfl

theorem M_one (c : ℕ) (x : Fin 4) (s : Bool) :
    M 1 c x s = if x ≠ 0 ∧ (x = 3 ↔ s = true) ∧ W x = c then 1 else 0 := by
  unfold M
  rw [card_cons 0 (fun l => P l c x s)]
  rw [Finset.sum_eq_single x]
  · by_cases h : x ≠ 0 ∧ (x = 3 ↔ s = true) ∧ W x = c
    · rw [if_pos h]
      rw [Finset.filter_true_of_mem]
      · simp
      · intro v _
        simp only [List.ofFn_zero, P, lastNZ, noZZ, List.head?, seed, hasDP, wt, List.mem_singleton]
        refine ⟨h.1, trivial, by simp, ?_, by simpa using h.2.2⟩
        constructor
        · rintro (h3 | h3)
          · exact h.2.1.mp h3.symm
          · exact h3.elim
        · intro hs; exact Or.inl (h.2.1.mpr hs).symm
    · rw [if_neg h]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hP
      apply h
      simp only [List.ofFn_zero, P, lastNZ, noZZ, List.head?, seed, hasDP, wt, List.mem_singleton] at hP
      obtain ⟨h1, -, -, h4, h5⟩ := hP
      refine ⟨h1, ?_, by simpa using h5⟩
      constructor
      · intro h3; exact h4.mp (Or.inl h3.symm)
      · intro hs; rcases h4.mpr hs with h3 | h3
        · exact h3.symm
        · exact h3.elim
  · intro a _ hax
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hP
    simp only [List.ofFn_zero, P, List.head?, Option.some.injEq] at hP
    exact hax hP.2.2.1
  · intro h; exact absurd (Finset.mem_univ x) h

theorem key (A B S X cx cb : Prop) [Decidable A] [Decidable B] [Decidable S] [Decidable X]
    [Decidable cx] [Decidable cb] (V c w : ℕ) (s : Bool) :
    (if A ∧ (cx ∧ cb ∧ B) ∧ ((X ∨ S) ↔ s = true) ∧ w + V = c then 1 else 0)
      = (if cx ∧ cb ∧ ((X ∨ True) ↔ s = true) ∧ w ≤ c then
            (if A ∧ B ∧ (S ↔ True) ∧ V = c - w then 1 else 0) else 0)
        + (if cx ∧ cb ∧ ((X ∨ false = true) ↔ s = true) ∧ w ≤ c then
            (if A ∧ B ∧ (S ↔ false = true) ∧ V = c - w then 1 else 0) else 0) := by
  have hiff : w + V = c ↔ w ≤ c ∧ V = c - w := by omega
  simp only [hiff]
  by_cases hA : A <;> by_cases hB : B <;> by_cases hS : S <;> by_cases hX : X <;>
    by_cases hx : cx <;> by_cases hb : cb <;> by_cases hL : w ≤ c <;> by_cases hE : V = c - w <;>
    cases s <;> simp [hA, hB, hS, hX, hx, hb, hL, hE]

theorem seed_cons3 (x b y : Fin 4) (L : List (Fin 4)) :
    seed (x :: b :: y :: L) ↔ (x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ seed (y :: L) := by
  have e1 : ((3 : Fin 4) = x ↔ x = 3) := eq_comm
  have e2 : ((3 : Fin 4) = b ↔ b = 3) := eq_comm
  simp only [seed, hasDP, List.mem_cons, e1, e2]
  tauto

theorem P_cons3 (x b y : Fin 4) (L : List (Fin 4)) (c : ℕ) (s : Bool) :
    P (x :: b :: y :: L) c x s ↔ lastNZ (y :: L) ∧ (¬(x = 0 ∧ b = 0) ∧ ¬(b = 0 ∧ y = 0) ∧ noZZ (y :: L))
      ∧ (((x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ seed (y :: L)) ↔ s = true)
      ∧ W x + W b + wt (y :: L) = c := by
  rw [P, seed_cons3]
  simp only [lastNZ, noZZ, wt, List.head?, true_and, Nat.add_assoc]

theorem P_cons1 (y : Fin 4) (L : List (Fin 4)) (c : ℕ) (s : Bool) :
    P (y :: L) c y s ↔ lastNZ (y :: L) ∧ noZZ (y :: L) ∧ (seed (y :: L) ↔ s = true) ∧ wt (y :: L) = c := by
  simp [P]

theorem ite_sum_zero {n : ℕ} (C : Prop) [Decidable C] (f : (Fin n → Fin 4) → ℕ) :
    (if C then ∑ v, f v else 0) = ∑ v, if C then f v else 0 := by
  split_ifs <;> simp

theorem M_rec (n c : ℕ) (x : Fin 4) (s : Bool) :
    M (n+3) c x s = ∑ b : Fin 4, ∑ y : Fin 4, ∑ s' : Bool,
      if ¬(x = 0 ∧ b = 0) ∧ ¬(b = 0 ∧ y = 0) ∧
          (((x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ s' = true) ↔ s = true) ∧ W x + W b ≤ c
      then M (n+1) (c - (W x + W b)) y s' else 0 := by
  have hM : ∀ y s' c', M (n+1) c' y s'
      = (univ.filter (fun v : Fin n → Fin 4 => P (y :: List.ofFn v) c' y s')).card := by
    intro y s' c'
    unfold M
    rw [card_cons n (fun l => P l c' y s')]
    rw [Finset.sum_eq_single y]
    · intro a _ hay
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hP
      exact hay (by simpa [P] using hP.2.2.1)
    · intro h; exact absurd (Finset.mem_univ y) h
  simp only [hM]
  unfold M
  rw [card_cons (n+2) (fun l => P l c x s)]
  rw [Finset.sum_eq_single x]
  · rw [card_cons (n+1) (fun l => P (x :: l) c x s)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [card_cons n (fun l => P (x :: b :: l) c x s)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [card_filter, ite_sum_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Fintype.sum_bool]
    simp only [P_cons3]
    simp only [P_cons1]
    apply key
  · intro a _ hax
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hP
    exact hax (by simpa [P] using hP.2.2.1)
  · intro h; exact absurd (Finset.mem_univ x) h

theorem W_pos (x b : Fin 4) (h : ¬(x = 0 ∧ b = 0)) : 1 ≤ W x + W b := by
  fin_cases x <;> fin_cases b <;> simp_all [W]

theorem M_low (t : ℕ) : ∀ c x s, c < t + 1 → M (2*t+1) c x s = 0 := by
  induction t with
  | zero =>
    intro c x s hc
    rw [M_one]
    have hc0 : c = 0 := by omega
    subst hc0
    split_ifs with h
    · exfalso; obtain ⟨h1, -, h3⟩ := h
      fin_cases x <;> simp_all [W]
    · rfl
  | succ t ih =>
    intro c x s hc
    have e : 2*(t+1)+1 = 2*t + 3 := by ring
    rw [e, M_rec]
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro y _
    apply Finset.sum_eq_zero; intro s' _
    split_ifs with h
    · have h1 := W_pos x b h.1
      exact ih _ _ _ (by omega)
    · rfl

def G (t h : ℕ) (x : Fin 4) (s : Bool) : ℤ :=
  if h = 0 then
    (if x = 0 then 12 * (t:ℤ) * 2^t else if (x = 1 ∨ x = 2) ∧ s = false then 12 * 2^t else 0)
  else
    (if x = 0 then (if s then (t:ℤ)*((t:ℤ)+1)*(7*(t:ℤ)+5)*2^t else (t:ℤ)*((t:ℤ)-1)*((t:ℤ)+1)*2^t)
     else if x = 3 then (if s then 12 * 2^t else 0)
     else (if s then 3*(t:ℤ)*(3*(t:ℤ)+5)*2^t else 3*(t:ℤ)*((t:ℤ)+1)*2^t))

theorem M_closed (t : ℕ) : ∀ h, h ≤ 1 → ∀ x s, (12:ℤ) * (M (2*t+1) (t+1+h) x s : ℤ) = G t h x s := by
  induction t with
  | zero =>
    intro h hh x s
    rw [M_one]
    interval_cases h <;> fin_cases x <;> cases s <;> simp [G, W]
  | succ t ih =>
    intro h hh x s
    have e : 2*(t+1)+1 = 2*t + 3 := by ring
    rw [e, M_rec]
    have hterm : ∀ b y s',
        (12:ℤ) * ((if ¬(x = 0 ∧ b = 0) ∧ ¬(b = 0 ∧ y = 0) ∧
            (((x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ s' = true) ↔ s = true) ∧ W x + W b ≤ t + 1 + 1 + h
          then M (2*t+1) (t + 1 + 1 + h - (W x + W b)) y s' else 0 : ℕ) : ℤ)
        = if ¬(x = 0 ∧ b = 0) ∧ ¬(b = 0 ∧ y = 0) ∧
            (((x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ s' = true) ↔ s = true)
          then (if W x + W b ≤ h + 1 then G t (h + 1 - (W x + W b)) y s' else 0) else 0 := by
      intro b y s'
      by_cases hc : ¬(x = 0 ∧ b = 0) ∧ ¬(b = 0 ∧ y = 0) ∧
            (((x = 3 ∨ b = 3 ∨ dp x b ∨ dp b y) ∨ s' = true) ↔ s = true)
      · have h1 := W_pos x b hc.1
        rw [if_pos hc]
        by_cases hw : W x + W b ≤ h + 1
        · rw [if_pos hw, if_pos (show _ ∧ _ ∧ _ ∧ W x + W b ≤ t + 1 + 1 + h from ⟨hc.1, hc.2.1, hc.2.2, by omega⟩)]
          have e2 : t + 1 + 1 + h - (W x + W b) = t + 1 + (h + 1 - (W x + W b)) := by omega
          rw [e2]
          exact ih _ (by omega) _ _
        · rw [if_neg hw]
          split_ifs with h2
          · rw [M_low t _ _ _ (by omega)]; simp
          · simp
      · rw [if_neg hc]
        rw [if_neg (fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
        simp
    simp only [Nat.cast_sum, Finset.mul_sum, hterm]
    interval_cases h <;> fin_cases x <;> cases s <;>
      simp [Fin.sum_univ_four, Fintype.sum_bool, W, dp, G] <;> push_cast <;> ring

def valid (l : List (Fin 4)) : Prop :=
  lastNZ l ∧ noZZ l ∧ (∃ x, l.head? = some x ∧ x ≠ 0) ∧ seed l

def VW (l : List (Fin 4)) (c : ℕ) : Prop := valid l ∧ wt l = c

def cnt (n c : ℕ) : ℕ := (univ.filter (fun w : Fin n → Fin 4 => VW (List.ofFn w) c)).card

theorem M_head (n c : ℕ) (y : Fin 4) (s : Bool) : M (n+1) c y s
    = (univ.filter (fun v : Fin n → Fin 4 => P (y :: List.ofFn v) c y s)).card := by
  unfold M
  rw [card_cons n (fun l => P l c y s)]
  rw [Finset.sum_eq_single y]
  · intro a _ hay
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hP
    exact hay (by simpa [P] using hP.2.2.1)
  · intro h; exact absurd (Finset.mem_univ y) h

theorem cnt_eq (n c : ℕ) : cnt (n+1) c = M (n+1) c 1 true + M (n+1) c 2 true + M (n+1) c 3 true := by
  unfold cnt
  rw [card_cons n (fun l => VW l c), M_head, M_head, M_head, Fin.sum_univ_four]
  have h0 : (univ.filter (fun v : Fin n → Fin 4 => VW ((0 : Fin 4) :: List.ofFn v) c)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hv
    obtain ⟨-, -, ⟨x, hx, hx0⟩, -⟩ := hv.1
    simp at hx; exact hx0 hx.symm
  have hx : ∀ a : Fin 4, a ≠ 0 → (univ.filter (fun v : Fin n → Fin 4 => VW (a :: List.ofFn v) c)) = univ.filter (fun v : Fin n → Fin 4 => P (a :: List.ofFn v) c a true) := by
    intro a ha
    apply Finset.filter_congr
    intro v _
    simp only [VW, valid, P, List.head?, Option.some.injEq, iff_true]
    constructor
    · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩; exact ⟨h1, h2, trivial, h4, h5⟩
    · rintro ⟨h1, h2, -, h4, h5⟩; exact ⟨⟨h1, h2, ⟨a, rfl, ha⟩, h4⟩, h5⟩
  rw [h0, hx 1 (by decide), hx 2 (by decide), hx 3 (by decide)]
  ring

theorem cnt_main (k : ℕ) : 2 * cnt (2*k+1) (k+2) = (k+1)*(3*k+2)*2^k := by
  have e := cnt_eq (2*k) (k+2)
  have h1 := M_closed k 1 le_rfl 1 true
  have h2 := M_closed k 1 le_rfl 2 true
  have h3 := M_closed k 1 le_rfl 3 true
  have ek : k + 1 + 1 = k + 2 := by ring
  rw [ek] at h1 h2 h3
  simp [G] at h1 h2 h3
  have : (12:ℤ) * (2 * (cnt (2*k+1) (k+2) : ℤ)) = 12 * (((k+1)*(3*k+2)*2^k : ℕ) : ℤ) := by
    rw [e]; push_cast
    linear_combination 2 * h1 + 2 * h2 + 24 * h3
  have h' : (2 * (cnt (2*k+1) (k+2) : ℤ)) = (((k+1)*(3*k+2)*2^k : ℕ) : ℤ) := by linarith
  exact_mod_cast h'

theorem cnt_small (k c : ℕ) (hc : c ≤ k + 1) : cnt (2*k+1) c = 0 := by
  rw [cnt_eq]
  rcases Nat.lt_or_ge c (k+1) with h | h
  · rw [M_low k c 1 true h, M_low k c 2 true h, M_low k c 3 true h]
  · have hck : c = k + 1 + 0 := by omega
    have h1 := M_closed k 0 (by norm_num) 1 true
    have h2 := M_closed k 0 (by norm_num) 2 true
    have h3 := M_closed k 0 (by norm_num) 3 true
    rw [← hck] at h1 h2 h3
    simp [G] at h1 h2 h3
    rw [h1, h2, h3]

end PC2

noncomputable section
open Classical

namespace PC2G

/-- Rules (a)–(h) of Mehiri–Nadji (arXiv:2509.12756, Fig. 2): cell `(i,j)` is threatened by two
contaminated cells `v, w` in one of the eight relative positions. `C a b` means cell `(a,b)` is
contaminated (row `a`, column `b`, 0-indexed). Terms with `i-1`/`j-1` carry `1 ≤ i`/`1 ≤ j`. -/
def Threat (C : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  (1 ≤ i ∧ 1 ≤ j ∧ C (i-1) (j-1) ∧ C (i+1) (j+1)) ∨   -- (a)
  (1 ≤ i ∧ 1 ≤ j ∧ C (i+1) (j-1) ∧ C (i-1) (j+1)) ∨   -- (b)
  (1 ≤ i ∧ C (i-1) j ∧ C (i+1) j) ∨                   -- (c)
  (1 ≤ j ∧ C i (j-1) ∧ C i (j+1)) ∨                   -- (d)
  (1 ≤ i ∧ 1 ≤ j ∧ C i (j-1) ∧ C (i-1) j) ∨           -- (e)
  (1 ≤ j ∧ C i (j-1) ∧ C (i+1) j) ∨                   -- (f)
  (C (i+1) j ∧ C i (j+1)) ∨                           -- (g)
  (1 ≤ i ∧ C (i-1) j ∧ C i (j+1))                     -- (h)

/-- `C` is closed under contamination inside the `n × m` grid. -/
def Closed (n m : ℕ) (C : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, i < n → j < m → Threat C i j → C i j

def InS {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < m), ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)) ∈ S

/-- The final contaminated set of Algorithm 1: the least closed set containing `S`. -/
def Contam {n m : ℕ} (S : Finset (Fin n × Fin m)) (i j : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Prop, (∀ a b, InS S a b → C a b) → Closed n m C → C i j

def Contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  ∀ p : Fin n × Fin m, Contam S p.1 p.2

theorem Threat_mono {C D : ℕ → ℕ → Prop} (hCD : ∀ a b, C a b → D a b) {i j : ℕ}
    (h : Threat C i j) : Threat D i j := by
  unfold Threat at *
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h3, h4⟩ | ⟨h1, h3, h4⟩
  · exact Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hCD _ _ h3, hCD _ _ h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hCD _ _ h3, hCD _ _ h4⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCD _ _ h3, hCD _ _ h4⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hCD _ _ h3, hCD _ _ h4⟩))))))

theorem contam_closed {n m : ℕ} (S : Finset (Fin n × Fin m)) : Closed n m (Contam S) := by
  intro i j hi hj hT C hS hC
  exact hC i j hi hj (Threat_mono (fun a b h => h C hS hC) hT)

theorem InS_contam {n m : ℕ} (S : Finset (Fin n × Fin m)) {a b : ℕ} (h : InS S a b) :
    Contam S a b := fun _ hS _ => hS a b h

theorem InS_bound {n m : ℕ} {S : Finset (Fin n × Fin m)} {a b : ℕ} (h : InS S a b) :
    a < n ∧ b < m := by
  obtain ⟨ha, hb, -⟩ := h; exact ⟨ha, hb⟩

/-- If some closed superset of `S` misses a grid cell, `S` is not contaminating. -/
theorem not_contaminating {n m : ℕ} (S : Finset (Fin n × Fin m)) (C : ℕ → ℕ → Prop)
    (hS : ∀ a b, InS S a b → C a b) (hC : Closed n m C) (i j : ℕ) (hi : i < n) (hj : j < m)
    (hnot : ¬ C i j) : ¬ Contaminating S := by
  intro h
  exact hnot (h (⟨i, hi⟩, ⟨j, hj⟩) C hS hC)

-- rule helpers
theorem rule_d {C : ℕ → ℕ → Prop} {i j : ℕ} (hj : 1 ≤ j) (h1 : C i (j-1)) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h1, h2⟩)))
theorem rule_e {C : ℕ → ℕ → Prop} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h1 : C i (j-1))
    (h2 : C (i-1) j) : Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hj, h1, h2⟩))))
theorem rule_f {C : ℕ → ℕ → Prop} {i j : ℕ} (hj : 1 ≤ j) (h1 : C i (j-1)) (h2 : C (i+1) j) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h1, h2⟩)))))
theorem rule_g {C : ℕ → ℕ → Prop} {i j : ℕ} (h1 : C (i+1) j) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
theorem rule_h {C : ℕ → ℕ → Prop} {i j : ℕ} (hi : 1 ≤ i) (h1 : C (i-1) j) (h2 : C i (j+1)) :
    Threat C i j := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, h1, h2⟩))))))

section two
variable {m : ℕ} (S : Finset (Fin 2 × Fin m))

def Emp (j : ℕ) : Prop := ¬ InS S 0 j ∧ ¬ InS S 1 j

def Cond1 : Prop := ¬ Emp S 0 ∧ ¬ Emp S (m-1)
def Cond2 : Prop := ∀ j, j + 1 < m → ¬ (Emp S j ∧ Emp S (j+1))
def Cond3 : Prop := (∃ j, j < m ∧ InS S 0 j ∧ InS S 1 j) ∨
  ∃ j, j + 1 < m ∧ ((InS S 0 j ∧ ¬ InS S 1 j ∧ InS S 1 (j+1) ∧ ¬ InS S 0 (j+1)) ∨
                    (InS S 1 j ∧ ¬ InS S 0 j ∧ InS S 0 (j+1) ∧ ¬ InS S 1 (j+1)))

def Full (j : ℕ) : Prop := Contam S 0 j ∧ Contam S 1 j

theorem K1 {j : ℕ} (hj : j < m) (hT : Threat (Contam S) 1 j) : Contam S 1 j :=
  contam_closed S 1 j (by norm_num) hj hT
theorem K0 {j : ℕ} (hj : j < m) (hT : Threat (Contam S) 0 j) : Contam S 0 j :=
  contam_closed S 0 j (by norm_num) hj hT

theorem step_right (h1 : Cond1 S) (h2 : Cond2 S) (b : ℕ) (hb : b + 1 < m) (hf : Full S b) :
    Full S (b+1) := by
  obtain ⟨f0, f1⟩ := hf
  have hb1 : (b + 1 - 1) = b := by omega
  by_cases hT : InS S 0 (b+1)
  · have k0 := InS_contam S hT
    exact ⟨k0, K1 S hb (rule_e (by norm_num) (by omega) (by rw [hb1]; exact f1) (by simpa using k0))⟩
  by_cases hB : InS S 1 (b+1)
  · have k1 := InS_contam S hB
    exact ⟨K0 S hb (rule_f (by omega) (by rw [hb1]; exact f0) (by simpa using k1)), k1⟩
  -- column b+1 empty
  have hne : b + 1 ≠ m - 1 := fun h => h1.2 (h ▸ ⟨hT, hB⟩)
  have hb2 : b + 2 < m := by omega
  have hn : ¬ Emp S (b+2) := fun h => h2 (b+1) hb2 ⟨⟨hT, hB⟩, h⟩
  unfold Emp at hn
  by_cases hT2 : InS S 0 (b+2)
  · have k0 : Contam S 0 (b+1) :=
      K0 S hb (rule_d (by omega) (by rw [hb1]; exact f0) (InS_contam S hT2))
    exact ⟨k0, K1 S hb (rule_e (by norm_num) (by omega) (by rw [hb1]; exact f1) (by simpa using k0))⟩
  · have hB2 : InS S 1 (b+2) := by tauto
    have k1 : Contam S 1 (b+1) :=
      K1 S hb (rule_d (by omega) (by rw [hb1]; exact f1) (InS_contam S hB2))
    exact ⟨K0 S hb (rule_f (by omega) (by rw [hb1]; exact f0) (by simpa using k1)), k1⟩

theorem step_left (h1 : Cond1 S) (h2 : Cond2 S) (b : ℕ) (hb : b + 1 < m) (hf : Full S (b+1)) :
    Full S b := by
  obtain ⟨f0, f1⟩ := hf
  have hbm : b < m := by omega
  by_cases hT : InS S 0 b
  · have k0 := InS_contam S hT
    exact ⟨k0, K1 S hbm (rule_h (by norm_num) (by simpa using k0) f1)⟩
  by_cases hB : InS S 1 b
  · have k1 := InS_contam S hB
    exact ⟨K0 S hbm (rule_g (by simpa using k1) f0), k1⟩
  have hb0 : b ≠ 0 := fun h => h1.1 (h ▸ ⟨hT, hB⟩)
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hn : ¬ Emp S b' := fun h => h2 b' (by omega) ⟨h, ⟨hT, hB⟩⟩
  unfold Emp at hn
  have e1 : b' + 1 - 1 = b' := by omega
  by_cases hT2 : InS S 0 b'
  · have k0 : Contam S 0 (b'+1) :=
      K0 S hbm (rule_d (by omega) (by rw [e1]; exact InS_contam S hT2) f0)
    exact ⟨k0, K1 S hbm (rule_h (by norm_num) (by simpa using k0) f1)⟩
  · have hB2 : InS S 1 b' := by tauto
    have k1 : Contam S 1 (b'+1) :=
      K1 S hbm (rule_d (by omega) (by rw [e1]; exact InS_contam S hB2) f1)
    exact ⟨K0 S hbm (rule_g (by simpa using k1) f0), k1⟩

theorem seed_full (h3 : Cond3 S) : ∃ j, j < m ∧ Full S j := by
  rcases h3 with ⟨j, hj, hT, hB⟩ | ⟨j, hj, ⟨hT, -, hB, -⟩ | ⟨hB, -, hT, -⟩⟩
  · exact ⟨j, hj, InS_contam S hT, InS_contam S hB⟩
  · have hjm : j < m := by omega
    have k0 := InS_contam S hT
    have k1' := InS_contam S hB
    exact ⟨j, hjm, k0, K1 S hjm (rule_h (by norm_num) (by simpa using k0) k1')⟩
  · have hjm : j < m := by omega
    have k1 := InS_contam S hB
    have k0' := InS_contam S hT
    exact ⟨j, hjm, K0 S hjm (rule_g (by simpa using k1) k0'), k1⟩

theorem suff (h1 : Cond1 S) (h2 : Cond2 S) (h3 : Cond3 S) : Contaminating S := by
  obtain ⟨j0, hj0, hf⟩ := seed_full S h3
  have up : ∀ d, j0 + d < m → Full S (j0 + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hf
    | succ d ih => intro h; exact step_right S h1 h2 (j0 + d) (by omega) (ih (by omega))
  have down : ∀ d, d ≤ j0 → Full S (j0 - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hf
    | succ d ih =>
      intro h
      have e : j0 - d = (j0 - (d+1)) + 1 := by omega
      have := ih (by omega)
      rw [e] at this
      exact step_left S h1 h2 _ (by omega) this
  have all : ∀ j, j < m → Full S j := by
    intro j hj
    rcases Nat.le_total j0 j with h | h
    · have := up (j - j0) (by omega); rwa [show j0 + (j - j0) = j by omega] at this
    · have := down (j0 - j) (by omega); rwa [show j0 - (j0 - j) = j by omega] at this
  intro p
  obtain ⟨i, j⟩ := p
  have hf := all j j.isLt
  fin_cases i
  · exact hf.1
  · exact hf.2

theorem closed_of (D : ℕ → ℕ → Prop) (h0 : ∀ a b, D a b → a < 2)
    (h1 : ∀ j, ¬ (D 0 j ∧ D 1 (j+1))) (h2 : ∀ j, ¬ (D 1 j ∧ D 0 (j+1)))
    (h3 : ∀ i j, 1 ≤ j → D i (j-1) → D i (j+1) → D i j) : Closed 2 m D := by
  intro i j hi hj hT
  rcases hT with ⟨a1, -, -, a4⟩ | ⟨a1, -, a3, -⟩ | ⟨a1, -, a4⟩ | ⟨a1, a3, a4⟩ |
    ⟨a1, a2, a3, a4⟩ | ⟨a1, a3, a4⟩ | ⟨a3, a4⟩ | ⟨a1, a3, a4⟩
  · have := h0 _ _ a4; omega
  · have := h0 _ _ a3; omega
  · have := h0 _ _ a4; omega
  · exact h3 i j a1 a3 a4
  · obtain rfl : i = 1 := by omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at a3 a4
    exact (h2 j' ⟨a3, a4⟩).elim
  · have := h0 _ _ a4
    obtain rfl : i = 0 := by omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at a3 a4
    exact (h1 j' ⟨a3, a4⟩).elim
  · have := h0 _ _ a3
    obtain rfl : i = 0 := by omega
    exact (h2 j ⟨a3, a4⟩).elim
  · obtain rfl : i = 1 := by omega
    exact (h1 j ⟨a3, a4⟩).elim

/-- Closed superset used when there is no seed. -/
def Cn (a b : ℕ) : Prop :=
  a < 2 ∧ b < m ∧ (InS S a b ∨ (Emp S b ∧ 1 ≤ b ∧ InS S a (b-1) ∧ InS S a (b+1)))

theorem nec3 (hm : 1 ≤ m) (hc : Contaminating S) : Cond3 S := by
  by_contra hn
  unfold Cond3 at hn
  push_neg at hn
  obtain ⟨F1, F2⟩ := hn
  have G1 : ∀ j, ¬ (InS S 0 j ∧ InS S 1 j) := fun j h => F1 j (InS_bound h.1).2 h.1 h.2
  have G2 : ∀ j, ¬ (InS S 0 j ∧ InS S 1 (j+1)) := by
    intro j ⟨p, q⟩
    exact G1 (j+1) ⟨(F2 j (InS_bound q).2).1 p (fun r => G1 j ⟨p, r⟩) q, q⟩
  have G3 : ∀ j, ¬ (InS S 1 j ∧ InS S 0 (j+1)) := by
    intro j ⟨p, q⟩
    exact G1 (j+1) ⟨q, (F2 j (InS_bound q).2).2 p (fun r => G1 j ⟨r, p⟩) q⟩
  have CF1 : ∀ j, ¬ (Cn S 0 j ∧ Cn S 1 j) := by
    rintro j ⟨⟨-, -, p⟩, ⟨-, -, q⟩⟩
    rcases p with p | ⟨pe, -, p1, -⟩ <;> rcases q with q | ⟨qe, -, q1, -⟩
    · exact G1 j ⟨p, q⟩
    · exact qe.1 p
    · exact pe.2 q
    · exact G1 _ ⟨p1, q1⟩
  have CF2 : ∀ j, ¬ (Cn S 0 j ∧ Cn S 1 (j+1)) := by
    rintro j ⟨⟨-, -, p⟩, ⟨-, -, q⟩⟩
    rcases p with p | ⟨pe, -, -, p2⟩ <;> rcases q with q | ⟨qe, -, q1, -⟩
    · exact G2 j ⟨p, q⟩
    · simp only [Nat.add_sub_cancel] at q1; exact G1 j ⟨p, q1⟩
    · exact G1 (j+1) ⟨p2, q⟩
    · simp only [Nat.add_sub_cancel] at q1; exact pe.2 q1
  have CF3 : ∀ j, ¬ (Cn S 1 j ∧ Cn S 0 (j+1)) := by
    rintro j ⟨⟨-, -, p⟩, ⟨-, -, q⟩⟩
    rcases p with p | ⟨pe, -, -, p2⟩ <;> rcases q with q | ⟨qe, -, q1, -⟩
    · exact G3 j ⟨p, q⟩
    · simp only [Nat.add_sub_cancel] at q1; exact G1 j ⟨q1, p⟩
    · exact G1 (j+1) ⟨q, p2⟩
    · simp only [Nat.add_sub_cancel] at q1; exact pe.1 q1
  have CF4 : ∀ i j, 1 ≤ j → Cn S i (j-1) → Cn S i (j+1) → Cn S i j := by
    intro i j hj p q
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at p
    obtain ⟨hi, -, p⟩ := p
    obtain ⟨-, hq, q⟩ := q
    refine ⟨hi, by omega, ?_⟩
    by_cases hx : InS S i (j'+1)
    · exact Or.inl hx
    right
    have e1 : j' + 1 + 1 - 1 = j' + 1 := by omega
    by_cases he : Emp S (j'+1)
    · refine ⟨he, by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        rcases p with p | ⟨-, -, -, p2⟩
        · exact p
        · exact (hx p2).elim
      · rcases q with q | ⟨-, -, q1, -⟩
        · exact q
        · rw [e1] at q1; exact (hx q1).elim
    · exfalso
      unfold Emp at he
      have p' : InS S i j' := by
        rcases p with p | ⟨-, -, -, p2⟩
        · exact p
        · exact (hx p2).elim
      interval_cases i
      · have : InS S 1 (j'+1) := by tauto
        exact G2 j' ⟨p', this⟩
      · have : InS S 0 (j'+1) := by tauto
        exact G3 j' ⟨p', this⟩
  have hC : Closed 2 m (Cn S) := closed_of (m := m) (Cn S) (fun a b h => h.1) CF2 CF3 CF4
  have hS : ∀ a b, InS S a b → Cn S a b := fun a b h =>
    ⟨(InS_bound h).1, (InS_bound h).2, Or.inl h⟩
  have c0 := hc (⟨0, by norm_num⟩, ⟨0, hm⟩) (Cn S) hS hC
  have c1 := hc (⟨1, by norm_num⟩, ⟨0, hm⟩) (Cn S) hS hC
  exact CF1 0 ⟨c0, c1⟩

theorem nec1 (hm : 1 ≤ m) (hc : Contaminating S) : Cond1 S := by
  constructor
  · intro he
    have hS : ∀ a b, InS S a b → (fun a b => a < 2 ∧ b < m ∧ 1 ≤ b) a b := by
      intro a b h
      obtain ⟨ha, hb⟩ := InS_bound h
      refine ⟨ha, hb, ?_⟩
      rcases Nat.eq_zero_or_pos b with rfl | hp
      · interval_cases a
        · exact (he.1 h).elim
        · exact (he.2 h).elim
      · exact hp
    have hC : Closed 2 m (fun a b => a < 2 ∧ b < m ∧ 1 ≤ b) := by
      intro i j hi hj hT; unfold Threat at hT; omega
    have := hc (⟨0, by norm_num⟩, ⟨0, hm⟩) _ hS hC
    simp at this
  · intro he
    have hS : ∀ a b, InS S a b → (fun a b => a < 2 ∧ b + 1 < m) a b := by
      intro a b h
      obtain ⟨ha, hb⟩ := InS_bound h
      refine ⟨ha, ?_⟩
      by_contra hb'
      obtain rfl : b = m - 1 := by omega
      interval_cases a
      · exact he.1 h
      · exact he.2 h
    have hC : Closed 2 m (fun a b => a < 2 ∧ b + 1 < m) := by
      intro i j hi hj hT; unfold Threat at hT; omega
    have := hc (⟨0, by norm_num⟩, ⟨m-1, by omega⟩) _ hS hC
    simp at this
    omega

theorem nec2 (hc : Contaminating S) : Cond2 S := by
  rintro j0 hj0 ⟨e0, e1⟩
  have hS : ∀ a b, InS S a b → (fun a b => a < 2 ∧ b < m ∧ b ≠ j0 ∧ b ≠ j0 + 1) a b := by
    intro a b h
    obtain ⟨ha, hb⟩ := InS_bound h
    refine ⟨ha, hb, ?_, ?_⟩
    · rintro rfl
      interval_cases a
      · exact e0.1 h
      · exact e0.2 h
    · rintro rfl
      interval_cases a
      · exact e1.1 h
      · exact e1.2 h
  have hC : Closed 2 m (fun a b => a < 2 ∧ b < m ∧ b ≠ j0 ∧ b ≠ j0 + 1) := by
    intro i j hi hj hT; unfold Threat at hT; omega
  have := hc (⟨0, by norm_num⟩, ⟨j0, by omega⟩) _ hS hC
  simp at this

/-- **Theorem A** (two rows). -/
theorem thmA (hm : 1 ≤ m) : Contaminating S ↔ Cond1 S ∧ Cond2 S ∧ Cond3 S :=
  ⟨fun h => ⟨nec1 S hm h, nec2 S h, nec3 S hm h⟩, fun ⟨h1, h2, h3⟩ => suff S h1 h2 h3⟩

end two
end PC2G

namespace PC2F
open PC2 PC2G Finset

def L (m : ℕ) (g : ℕ → Fin 4) : List (Fin 4) := List.ofFn (fun j : Fin m => g j)

theorem L_zero (g : ℕ → Fin 4) : L 0 g = [] := rfl

theorem L_succ (m : ℕ) (g : ℕ → Fin 4) : L (m+1) g = g 0 :: L m (fun n => g (n+1)) := by
  simp [L, List.ofFn_succ]

theorem L_nil (m : ℕ) (g : ℕ → Fin 4) : L m g = [] ↔ m = 0 := by
  cases m <;> simp [L_zero, L_succ]

theorem L_head (m : ℕ) (g : ℕ → Fin 4) : (L (m+1) g).head? = some (g 0) := by
  rw [L_succ]; rfl

theorem lastNZ_cons (a : Fin 4) (l : List (Fin 4)) :
    lastNZ (a :: l) ↔ (l = [] ∧ a ≠ 0) ∨ (l ≠ [] ∧ lastNZ l) := by
  cases l <;> simp [lastNZ]

theorem noZZ_cons (a : Fin 4) (l : List (Fin 4)) :
    noZZ (a :: l) ↔ (∀ b, l.head? = some b → ¬(a = 0 ∧ b = 0)) ∧ noZZ l := by
  cases l <;> simp [noZZ]

theorem hasDP_cons (a : Fin 4) (l : List (Fin 4)) :
    hasDP (a :: l) ↔ (∃ b, l.head? = some b ∧ dp a b) ∨ hasDP l := by
  cases l <;> simp [hasDP]

theorem lastNZ_L : ∀ (m : ℕ) (g : ℕ → Fin 4), lastNZ (L m g) ↔ 1 ≤ m ∧ g (m-1) ≠ 0 := by
  intro m
  induction m with
  | zero => intro g; simp [L_zero, lastNZ]
  | succ m ih =>
    intro g
    rw [L_succ, lastNZ_cons, ih]
    cases m with
    | zero => simp [L_zero]
    | succ m => simp [L_nil]

theorem noZZ_L : ∀ (m : ℕ) (g : ℕ → Fin 4),
    noZZ (L m g) ↔ ∀ j, j + 1 < m → ¬(g j = 0 ∧ g (j+1) = 0) := by
  intro m
  induction m with
  | zero => intro g; simp [L_zero, noZZ]
  | succ m ih =>
    intro g
    rw [L_succ, noZZ_cons, ih]
    cases m with
    | zero => simp [L_zero]
    | succ m =>
      rw [L_head]
      constructor
      · rintro ⟨h0, h⟩ j hj
        cases j with
        | zero => exact h0 _ rfl
        | succ j => exact h j (by omega)
      · intro h
        exact ⟨fun b hb => by cases hb; exact h 0 (by omega), fun j hj => h (j+1) (by omega)⟩

theorem hasDP_L : ∀ (m : ℕ) (g : ℕ → Fin 4),
    hasDP (L m g) ↔ ∃ j, j + 1 < m ∧ dp (g j) (g (j+1)) := by
  intro m
  induction m with
  | zero => intro g; simp [L_zero, hasDP]
  | succ m ih =>
    intro g
    rw [L_succ, hasDP_cons, ih]
    cases m with
    | zero => simp [L_zero]
    | succ m =>
      rw [L_head]
      constructor
      · rintro (⟨b, hb, h⟩ | ⟨j, hj, h⟩)
        · cases hb; exact ⟨0, by omega, h⟩
        · exact ⟨j+1, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => exact Or.inl ⟨_, rfl, h⟩
        | succ j => exact Or.inr ⟨j, by omega, h⟩

theorem mem3_L (m : ℕ) (g : ℕ → Fin 4) : (3 : Fin 4) ∈ L m g ↔ ∃ j, j < m ∧ g j = 3 := by
  simp only [L, List.mem_ofFn]
  constructor
  · rintro ⟨y, h⟩; exact ⟨y, y.2, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩

theorem head_L (m : ℕ) (g : ℕ → Fin 4) :
    (∃ x, (L m g).head? = some x ∧ x ≠ 0) ↔ 1 ≤ m ∧ g 0 ≠ 0 := by
  cases m with
  | zero => simp [L_zero]
  | succ m => rw [L_head]; simp

theorem wt_L : ∀ (m : ℕ) (g : ℕ → Fin 4), wt (L m g) = ∑ j ∈ range m, W (g j) := by
  intro m
  induction m with
  | zero => intro g; simp [L_zero, wt]
  | succ m ih =>
    intro g
    rw [L_succ, wt, ih, Finset.sum_range_succ']
    ring

theorem code_gen (p q : Prop) [Decidable p] [Decidable q] :
    ((¬ p ∧ ¬ q) ↔ (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0)) = 0) ∧
    ((p ∧ q) ↔ (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0)) = 3) ∧
    ((p ∧ ¬ q) ↔ (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0)) = 1) ∧
    ((q ∧ ¬ p) ↔ (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0)) = 2) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

def top (v : Fin 4) : Prop := v = 1 ∨ v = 3
def bot (v : Fin 4) : Prop := v = 2 ∨ v = 3

theorem inv_gen (p q : Prop) [Decidable p] [Decidable q] :
    (p ↔ top (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0))) ∧
    (q ↔ bot (if p then (if q then (3 : Fin 4) else 1) else (if q then 2 else 0))) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, top, bot]

section bridge
variable {m : ℕ} (S : Finset (Fin 2 × Fin m))

/-- Column code: 0 empty, 1 top only, 2 bottom only, 3 full. -/
def colw (j : Fin m) : Fin 4 :=
  if ((0 : Fin 2), j) ∈ S then (if ((1 : Fin 2), j) ∈ S then 3 else 1)
  else (if ((1 : Fin 2), j) ∈ S then 2 else 0)

def fS (j : ℕ) : Fin 4 := if h : j < m then colw S ⟨j, h⟩ else 0

theorem ofFn_colw : List.ofFn (colw S) = L m (fS S) := by
  unfold L; congr 1; funext j; simp [fS]

theorem InS0 {j : ℕ} (hj : j < m) : InS S 0 j ↔ ((0 : Fin 2), (⟨j, hj⟩ : Fin m)) ∈ S :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by norm_num, hj, h⟩⟩
theorem InS1 {j : ℕ} (hj : j < m) : InS S 1 j ↔ ((1 : Fin 2), (⟨j, hj⟩ : Fin m)) ∈ S :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by norm_num, hj, h⟩⟩

theorem codes {j : ℕ} (hj : j < m) :
    (Emp S j ↔ fS S j = 0) ∧ ((InS S 0 j ∧ InS S 1 j) ↔ fS S j = 3) ∧
    ((InS S 0 j ∧ ¬ InS S 1 j) ↔ fS S j = 1) ∧ ((InS S 1 j ∧ ¬ InS S 0 j) ↔ fS S j = 2) := by
  unfold Emp
  rw [InS0 S hj, InS1 S hj]
  simp only [fS, hj, dite_true, colw]
  exact code_gen _ _

theorem emp_iff (j : ℕ) : Emp S j ↔ fS S j = 0 := by
  by_cases hj : j < m
  · exact (codes S hj).1
  · have a : ¬ InS S 0 j := fun ⟨_, h, _⟩ => hj h
    have b : ¬ InS S 1 j := fun ⟨_, h, _⟩ => hj h
    simp [Emp, a, b, fS, hj]

theorem valid_iff (hm : 1 ≤ m) : valid (List.ofFn (colw S)) ↔ Cond1 S ∧ Cond2 S ∧ Cond3 S := by
  rw [ofFn_colw]
  unfold valid seed Cond1 Cond2 Cond3
  rw [lastNZ_L, noZZ_L, head_L, mem3_L, hasDP_L]
  simp only [emp_iff]
  have e3 : (∃ j, j < m ∧ fS S j = 3) ↔ ∃ j, j < m ∧ InS S 0 j ∧ InS S 1 j := by
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, (codes S hj).2.1.2 h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, (codes S hj).2.1.1 h⟩
  have e4 : (∃ j, j + 1 < m ∧ dp (fS S j) (fS S (j+1))) ↔
      ∃ j, j + 1 < m ∧ ((InS S 0 j ∧ ¬ InS S 1 j ∧ InS S 1 (j+1) ∧ ¬ InS S 0 (j+1)) ∨
                    (InS S 1 j ∧ ¬ InS S 0 j ∧ InS S 0 (j+1) ∧ ¬ InS S 1 (j+1))) := by
    apply exists_congr; intro j
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      have c0 := codes S (show j < m by omega)
      have c1 := codes S hj
      unfold dp at h
      rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · have a := c0.2.2.1.2 p; have b := c1.2.2.2.2 q
        exact Or.inl ⟨a.1, a.2, b.1, b.2⟩
      · have a := c0.2.2.2.2 p; have b := c1.2.2.1.2 q
        exact Or.inr ⟨a.1, a.2, b.1, b.2⟩
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      have c0 := codes S (show j < m by omega)
      have c1 := codes S hj
      unfold dp
      rcases h with ⟨p, p', q, q'⟩ | ⟨p, p', q, q'⟩
      · exact Or.inl ⟨c0.2.2.1.1 ⟨p, p'⟩, c1.2.2.2.1 ⟨q, q'⟩⟩
      · exact Or.inr ⟨c0.2.2.2.1 ⟨p, p'⟩, c1.2.2.1.1 ⟨q, q'⟩⟩
  rw [e3, e4]
  constructor
  · rintro ⟨⟨-, a⟩, b, ⟨-, c⟩, d⟩; exact ⟨⟨c, a⟩, b, d⟩
  · rintro ⟨⟨c, a⟩, b, d⟩; exact ⟨⟨hm, a⟩, b, ⟨hm, c⟩, d⟩

theorem card_colw : S.card = wt (List.ofFn (colw S)) := by
  rw [ofFn_colw, wt_L]
  rw [← Fin.sum_univ_eq_sum_range (fun j => W (fS S j))]
  have : S.card = ∑ p : Fin 2 × Fin m, (if p ∈ S then 1 else 0) := by
    rw [Finset.sum_boole]; simp
  rw [this, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  simp only [fS, j.isLt, dite_true, colw]
  by_cases h0 : ((0 : Fin 2), j) ∈ S <;> by_cases h1 : ((1 : Fin 2), j) ∈ S <;>
    simp [h0, h1, W] <;> decide

end bridge

def uncol {m : ℕ} (w : Fin m → Fin 4) : Finset (Fin 2 × Fin m) :=
  univ.filter (fun p => if p.1 = 0 then top (w p.2) else bot (w p.2))

def colEquiv (m : ℕ) : Finset (Fin 2 × Fin m) ≃ (Fin m → Fin 4) where
  toFun S := colw S
  invFun w := uncol w
  left_inv S := by
    ext ⟨i, j⟩
    simp only [uncol, mem_filter, mem_univ, true_and]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [if_pos rfl]; unfold colw; exact (inv_gen _ _).1.symm
    · rw [if_neg (by decide)]; unfold colw; exact (inv_gen _ _).2.symm
  right_inv w := by
    funext j
    have m0 : ((0 : Fin 2), j) ∈ uncol w ↔ top (w j) := by simp [uncol]
    have m1 : ((1 : Fin 2), j) ∈ uncol w ↔ bot (w j) := by simp [uncol]
    show colw (uncol w) j = w j
    unfold colw
    simp only [m0, m1]
    generalize w j = a
    fin_cases a <;> simp [top, bot]

theorem count_eq (m c : ℕ) (hm : 1 ≤ m) :
    (univ.filter (fun S : Finset (Fin 2 × Fin m) => S.card = c ∧ Contaminating S)).card
      = cnt m c := by
  unfold cnt
  apply Finset.card_equiv (colEquiv m)
  intro S
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  change S.card = c ∧ Contaminating S ↔ VW (List.ofFn (colw S)) c
  unfold VW
  rw [valid_iff S hm, ← thmA S hm, ← card_colw S]
  tauto

/-- **Conjecture 2 of Mehiri–Nadji (arXiv:2509.12756)**, lower bound: every contaminating set of
the `2 × (2k+1)` grid has at least `k+2` cells. -/
theorem conj2_lower (k : ℕ) (S : Finset (Fin 2 × Fin (2*k+1))) (hS : Contaminating S) :
    k + 2 ≤ S.card := by
  by_contra h
  push_neg at h
  have e := count_eq (2*k+1) S.card (by omega)
  rw [cnt_small k S.card (by omega)] at e
  have : S ∈ univ.filter (fun T : Finset (Fin 2 × Fin (2*k+1)) => T.card = S.card ∧ Contaminating T) := by
    simp [hS]
  rw [Finset.card_eq_zero] at e
  rw [e] at this
  simp at this

/-- **Conjecture 2 of Mehiri–Nadji (arXiv:2509.12756)**: the number of minimum contaminating sets of
the `2 × (2k+1)` grid (all of size `k+2`) is `(k+1)(3k+2)2^(k-1)`, for `k ≥ 1`. -/
theorem conj2_count (k : ℕ) (hk : 1 ≤ k) :
    (univ.filter (fun S : Finset (Fin 2 × Fin (2*k+1)) => S.card = k + 2 ∧ Contaminating S)).card
      = (k+1)*(3*k+2)*2^(k-1) := by
  rw [count_eq (2*k+1) (k+2) (by omega)]
  have h := cnt_main k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ] at h ⊢
  nlinarith [h]

theorem conj2_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset (Fin 2 × Fin (2*k+1)), Contaminating S ∧ S.card = k + 2 := by
  have h := conj2_count k hk
  have hpos : 0 < (univ.filter (fun S : Finset (Fin 2 × Fin (2*k+1)) =>
      S.card = k + 2 ∧ Contaminating S)).card := by rw [h]; positivity
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hS
  exact ⟨S, hS.2, hS.1⟩

/-! ## Specification hardening (audit follow-up) -/

/-- off-grid cells are never contaminated, so `Threat` reading `C` outside the grid is harmless -/
theorem contam_in_grid {n m : ℕ} (S : Finset (Fin n × Fin m)) {i j : ℕ} (h : Contam S i j) :
    i < n ∧ j < m := by
  have := h (fun a b => a < n ∧ b < m ∧ Contam S a b)
    (fun a b hab => ⟨(InS_bound hab).1, (InS_bound hab).2, InS_contam S hab⟩)
    (fun a b ha hb hT => ⟨ha, hb, contam_closed S a b ha hb
      (Threat_mono (fun _ _ hc => hc.2.2) hT)⟩)
  exact ⟨this.1, this.2.1⟩

/-- optimal (minimum-cardinality) contaminating sets -/
def Optimal {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  Contaminating S ∧ ∀ T : Finset (Fin n × Fin m), Contaminating T → S.card ≤ T.card

/-- **Conjecture 2, single statement**: `α_{2,2k+1} = (k+1)(3k+2)2^(k-1)` for `k ≥ 1`. -/
theorem conj2_alpha (k : ℕ) (hk : 1 ≤ k) :
    (univ.filter (fun S : Finset (Fin 2 × Fin (2*k+1)) => Optimal S)).card
      = (k+1)*(3*k+2)*2^(k-1) := by
  rw [← conj2_count k hk]
  congr 1
  ext S
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hS, hmin⟩
    obtain ⟨T, hT, hTc⟩ := conj2_exists k hk
    have := hmin T hT
    have := conj2_lower k S hS
    exact ⟨by omega, hS⟩
  · rintro ⟨hc, hS⟩
    exact ⟨hS, fun T hT => by have := conj2_lower k T hT; omega⟩

end PC2F

#print axioms PC2F.conj2_lower
#print axioms PC2F.conj2_exists
#print axioms PC2F.conj2_count
#print axioms PC2F.conj2_alpha
#print axioms PC2F.contam_in_grid
