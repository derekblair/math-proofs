import Mathlib
namespace ParityJoin
open Finset
noncomputable section

abbrev Pair := ℝ × ℝ

def series (a b : Pair) : Pair := (a.1*b.1,a.2*b.2)
def parallel (a b : Pair) : Pair := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)
def ratio (a : Pair) : ℝ := a.2/a.1

def parityWeight (a : Pair) (odd : Bool) : ℝ := if odd then a.2 else a.1

theorem parity_factor (a : Pair) (h : a.1≠0) (odd : Bool) :
    parityWeight a odd = a.1*(if odd then ratio a else 1) := by
  cases odd <;> simp [parityWeight,ratio]
  field_simp

theorem series_ratio (a b : Pair) :
    ratio (series a b)=ratio a*ratio b := by
  unfold ratio series
  dsimp
  rw [div_mul_div_comm]

theorem parallel_ratio (a b : Pair) (ha : 0<a.1) (hb : 0<b.1) (ha2 : 0≤a.2) (hb2 : 0≤b.2) :
    ratio (parallel a b) = (ratio a+ratio b)/(1+ratio a*ratio b) := by
  unfold ratio parallel
  dsimp
  have h1 : 0<a.1*b.1+a.2*b.2 := by positivity
  have h2 : 0<1+(a.2/a.1)*(b.2/b.1) := by positivity
  field_simp
  ring

def copies (a : ℝ) : ℕ → Pair
| 0=>(1,0)
| n+1=>parallel (copies a n) (1,a)

theorem copies_sum_diff (a : ℝ) (n : ℕ) :
    (copies a n).1+(copies a n).2=(1+a)^n ∧
    (copies a n).1-(copies a n).2=(1-a)^n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    constructor
    · calc
        _ = ((copies a n).1+(copies a n).2)*(1+a) := by rw [copies]; unfold parallel; dsimp; ring
        _ = _ := by rw [ih.1,pow_succ]
    · calc
        _ = ((copies a n).1-(copies a n).2)*(1-a) := by rw [copies]; unfold parallel; dsimp; ring
        _ = _ := by rw [ih.2,pow_succ]

theorem copies_formula (a : ℝ) (n : ℕ) :
    copies a n=(((1+a)^n+(1-a)^n)/2,((1+a)^n-(1-a)^n)/2) := by
  obtain ⟨h1,h2⟩:=copies_sum_diff a n
  apply Prod.ext <;> dsimp <;> linarith

theorem p2_formula (a : ℝ) :
    ratio (copies a 2)=2*a/(1+a^2) := by
  rw [copies_formula]
  unfold ratio
  dsimp
  ring_nf

theorem p5_formula (a : ℝ) :
    ratio (copies a 5)=(5*a+10*a^3+a^5)/(1+10*a^2+5*a^4) := by
  rw [copies_formula]
  unfold ratio
  dsimp
  ring_nf

def W (n : ℕ) (a h : ℝ) : ℝ := ((1+a)^n+(1-a)^n)/2+h*((1+a)^n-(1-a)^n)/2

theorem add_ignored (n : ℕ) (a h : ℝ) :
    (parallel (copies a n) (1,h)).1=W n a h := by
  rw [copies_formula]
  unfold parallel W
  dsimp
  ring

theorem at_most_one_inclusion (n : ℕ) (s : Finset (Fin n)) :
    (∑ i : Fin n,if s⊆{i} then (1:ℤ) else 0) -
    ((n:ℤ)-1)*(if s=∅ then 1 else 0) =
    if s.card≤1 then 1 else 0 := by
  by_cases he:s=∅
  · subst s
    simp
  by_cases h1:s.card=1
  · obtain ⟨i,rfl⟩:=card_eq_one.mp h1
    simp
  have hp : 0<s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hlarge : ¬s.card≤1 := by omega
  have hnsub : ∀ i : Fin n,¬s⊆{i} := by
    intro i hi
    have h := card_le_card hi
    simp at h
    omega
  simp [hnsub,he,hlarge]

theorem notB_n_formula (n : ℕ) (a h : ℝ) (hn : 0<n) :
    (1-(n:ℝ))*(1-a^2)^n+(n:ℝ)*(1+a*h)^2*(1-a^2)^(n-1) =
    (1-a^2)^(n-1)*(1+((n:ℝ)-1)*a^2+2*(n:ℝ)*a*h+(n:ℝ)*a^2*h^2) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [Nat.succ_sub_one, pow_succ]
  ring

end
end ParityJoin
#print axioms ParityJoin.parity_factor
#print axioms ParityJoin.series_ratio
#print axioms ParityJoin.parallel_ratio
#print axioms ParityJoin.copies_sum_diff
#print axioms ParityJoin.copies_formula
#print axioms ParityJoin.p2_formula
#print axioms ParityJoin.p5_formula
#print axioms ParityJoin.add_ignored
#print axioms ParityJoin.at_most_one_inclusion
#print axioms ParityJoin.notB_n_formula
