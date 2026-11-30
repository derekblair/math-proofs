import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Fintype.Pi

namespace DeletionTwo

def samples (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 2

abbrev Word (n : ℕ) := Fin n → Bool

def positions (w : Word n) (b : Bool) : Finset (Fin n) := Finset.univ.filter (fun i => w i = b)

theorem sample_card : (samples n).card = n.choose 2 := by
  simp [samples, Finset.card_powersetCard]

theorem sample_two (s : Finset (Fin n)) (hs : s ∈ samples n) : s.card = 2 :=
  (Finset.mem_powersetCard.mp hs).2

theorem sample_nonempty (s : Finset (Fin n)) (hs : s ∈ samples n) : s.Nonempty :=
  Finset.card_pos.mp (by rw [sample_two s hs]; decide)

def sampleWord (w : Word n) (s : ↥(samples n)) : Bool × Bool :=
  (w (s.1.min' (sample_nonempty s.1 s.2)), w (s.1.max' (sample_nonempty s.1 s.2)))

theorem sample_pair (s : ↥(samples n)) :
    ∀ i ∈ s.1, i = s.1.min' (sample_nonempty s.1 s.2) ∨
      i = s.1.max' (sample_nonempty s.1 s.2) := by
  rcases Finset.card_eq_two.mp (sample_two s.1 s.2) with ⟨a,b,hab,he⟩
  intro i hi
  have ha : a ∈ s.1 := by simp [he]
  have hb : b ∈ s.1 := by simp [he]
  have hi' : i = a ∨ i = b := by simpa [he] using hi
  let k := sample_nonempty s.1 s.2
  have hmin : s.1.min' k ∈ s.1 := Finset.min'_mem _ _
  have hmax : s.1.max' k ∈ s.1 := Finset.max'_mem _ _
  have hm' : s.1.min' k = a ∨ s.1.min' k = b := by simpa [he] using hmin
  have hM' : s.1.max' k = a ∨ s.1.max' k = b := by simpa [he] using hmax
  change i = s.1.min' k ∨ i = s.1.max' k
  rcases hm' with hm|hm <;> rcases hM' with hM|hM
  · exfalso
    have h1 : s.1.min' k ≤ b := Finset.min'_le s.1 b hb
    have h2 : b ≤ s.1.max' k := Finset.le_max' s.1 b hb
    rw [hm] at h1
    rw [hM] at h2
    exact hab (le_antisymm h1 h2)
  · rw [hm,hM]
    exact hi'
  · rw [hm,hM]
    exact hi'.symm
  · exfalso
    have h1 : s.1.min' k ≤ a := Finset.min'_le s.1 a ha
    have h2 : a ≤ s.1.max' k := Finset.le_max' s.1 a ha
    rw [hm] at h1
    rw [hM] at h2
    exact hab (le_antisymm h2 h1)

theorem sample_diagonal_iff (w : Word n) (s : ↥(samples n)) (b : Bool) :
    sampleWord w s = (b,b) ↔ s.1 ⊆ positions w b := by
  change (w (s.1.min' _) , w (s.1.max' _)) = (b,b) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · intro ⟨hx,hy⟩ i hi
    have he := sample_pair s i hi
    rcases he with e|e
    · simp [positions,e,hx]
    · simp [positions,e,hy]
  · intro h
    constructor
    · simpa [positions] using h (Finset.min'_mem s.1 (sample_nonempty s.1 s.2))
    · simpa [positions] using h (Finset.max'_mem s.1 (sample_nonempty s.1 s.2))

theorem sample_diag_count (w : Word n) (b : Bool) :
    ((samples n).filter (fun s => s ⊆ positions w b)).card =
      ((positions w b).card).choose 2 := by
  have he : (samples n).filter (fun s => s ⊆ positions w b) = (positions w b).powersetCard 2 := by
    ext s
    simp [samples, and_comm]
  rw [he, Finset.card_powersetCard]

theorem monotone_no_reverse (w : Word n) (hw : Monotone w) (s : ↥(samples n)) :
    sampleWord w s ≠ (true,false) := by
  intro h
  change (w (s.1.min' _) , w (s.1.max' _)) = (true,false) at h
  rw [Prod.mk.injEq] at h
  have hmo := hw (Finset.min'_le s.1 _ (Finset.max'_mem s.1 (sample_nonempty s.1 s.2)))
  rw [h.1,h.2] at hmo
  exact (by decide : ¬ true ≤ false) hmo

def rowCount (w : Word n) (b : Bool × Bool) : ℕ :=
  ((samples n).attach.filter (fun s => sampleWord w s = b)).card

theorem rowCount_diagonal (w : Word n) (b : Bool) :
    rowCount w (b,b) = ((positions w b).card).choose 2 := by
  unfold rowCount
  have h :
      ((samples n).attach.filter (fun s => sampleWord w s = (b,b))) =
        ((samples n).attach.filter (fun s : ↥(samples n) => s.1 ⊆ positions w b)) := by
    ext s
    simp [sample_diagonal_iff]
  rw [h, Finset.filter_attach (fun s : Finset (Fin n) => s ⊆ positions w b) (samples n),
    Finset.card_map, Finset.card_attach, sample_diag_count]

theorem rowCount_reverse_eq_zero (w : Word n) (hw : Monotone w) :
    rowCount w (true,false) = 0 := by
  unfold rowCount
  rw [Finset.filter_false_of_mem]
  · simp
  · exact fun s _ => monotone_no_reverse w hw s

theorem positions_card_sum (w : Word n) :
    (positions w false).card + (positions w true).card = n := by
  have hh : (fun i => ¬ w i = false) = (fun i : Fin n => w i = true) := by
    funext i
    cases w i <;> simp
  simpa [positions, hh] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => w i = false))

theorem choose_add_two (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hrs (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.add_comm]
    change ((a+1)+b).choose 2 = (a+1).choose 2 + b.choose 2 + (a+1)*b
    rw [show (a+1)+b = (a+b)+1 by omega, hrs (a+b), hrs a, ih, Nat.add_mul, Nat.one_mul]
    omega


open scoped BigOperators

theorem rowCount_sum (w : Word n) :
    rowCount w (false,false) + rowCount w (false,true) + rowCount w (true,false) +
      rowCount w (true,true) = n.choose 2 := by
  have hh : (Finset.univ : Finset (Bool × Bool)) =
      {(false,false), (false,true), (true,false), (true,true)} := by decide
  have h := Finset.card_eq_sum_card_fiberwise (s := (samples n).attach)
    (t := (Finset.univ : Finset (Bool × Bool))) (f := sampleWord w)
    (fun _ _ => by simp)
  have hs := h.symm
  rw [hh] at hs
  simpa [rowCount, Finset.card_attach, sample_card, Nat.add_assoc] using hs

theorem rowCount_mixed (w : Word n) :
    rowCount w (false,true) + rowCount w (true,false) =
      (positions w false).card * (positions w true).card := by
  have h := rowCount_sum w
  rw [rowCount_diagonal, rowCount_diagonal] at h
  have h' := congrArg (fun m : ℕ => m.choose 2) (positions_card_sum w)
  dsimp only at h'
  rw [choose_add_two] at h'
  omega

def sortedN (n j : ℕ) : Word n := fun i => decide (n-j ≤ i.val)

theorem sortedN_monotone (n j : ℕ) : Monotone (sortedN n j) := by
  intro x y h
  have hi : x.val ≤ y.val := h
  unfold sortedN
  by_cases hx : n-j ≤ x.val
  · have hy : n-j ≤ y.val := hx.trans hi
    simp [hx,hy]
  · simp [hx]

theorem sortedN_true_card (n j : ℕ) (hj : j≤n) :
    (positions (sortedN n j) true).card = j := by
  let e : Fin j ↪ Fin n :=
    ⟨fun i => ⟨n-j+i.val, by have hi := i.isLt; omega⟩,
      by intro u v h; have hh := congrArg Fin.val h; apply Fin.ext; dsimp at hh; omega⟩
  have he : positions (sortedN n j) true = Finset.univ.map e := by
    ext i
    simp only [positions, sortedN, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_map]
    constructor
    · intro h
      refine ⟨⟨i.val-(n-j), by have hi := i.isLt; omega⟩, ?_⟩
      apply Fin.ext
      dsimp [e]
      omega
    · rintro ⟨x,h⟩
      have hh := congrArg Fin.val h
      dsimp [e] at hh
      omega
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem sortedN_false_card (n j : ℕ) (hj : j≤n) :
    (positions (sortedN n j) false).card = n-j := by
  have hh := positions_card_sum (sortedN n j)
  rw [sortedN_true_card n j hj] at hh
  omega

def complemented (w : Word n) : Word n := fun i => !(w i)

theorem rowCount_complement (w : Word n) (a b : Bool) :
    rowCount (complemented w) (a,b) = rowCount w (!a,!b) := by
  unfold rowCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_attach, true_and, sampleWord, complemented, Prod.mk.injEq]
  simp

#print axioms rowCount_sum
#print axioms rowCount_mixed
#print axioms sortedN_monotone
#print axioms sortedN_true_card
#print axioms rowCount_complement

#print axioms rowCount_diagonal
#print axioms rowCount_reverse_eq_zero
#print axioms positions_card_sum
#print axioms choose_add_two
#print axioms sample_card
#print axioms sample_diagonal_iff
#print axioms sample_diag_count
#print axioms monotone_no_reverse
end DeletionTwo


namespace FiniteInfoRadius

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A B : Type*} [Fintype A] [Fintype B]

/-- A finite probability mass function. -/
def Mass (p : B → R) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- Output distribution under the input prior. -/
def marginal (p : A → R) (W : A → B → R) (y : B) : R :=
  ∑ x, p x * W x y

def ent (lg : R → R) (w : B → R) : R :=
  -(∑ y, w y * lg (w y))

def kl (lg : R → R) (w q : B → R) : R :=
  ∑ y, w y * (lg (w y) - lg (q y))

def mutualInfo (lg : R → R) (p : A → R) (W : A → B → R) : R :=
  ent lg (marginal p W) - ∑ x, p x * ent lg (W x)

theorem marginal_mass (p : A → R) (W : A → B → R)
    (hp : Mass p) (hW : ∀ x, Mass (W x)) : Mass (marginal p W) := by
  refine ⟨fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hW x).1 y)), ?_⟩
  calc
    ∑ y, marginal p W y = ∑ x, ∑ y, p x * W x y := Finset.sum_comm
    _ = ∑ x, p x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, (hW x).2, mul_one]
    _ = 1 := hp.2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem radius_identity (lg : R → R) (p : A → R) (W : A → B → R) (q : B → R) :
    (∑ x, p x * kl lg (W x) q) =
      mutualInfo lg p W + kl lg (marginal p W) q := by
  have hxy : (∑ x, p x * ∑ y, W x y * lg (q y)) =
      ∑ y, marginal p W y * lg (q y) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [marginal, Finset.sum_mul]
  simp only [kl, ent, mutualInfo, mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [hxy]
  ring

/-- Gibbs inequality for explicit finite masses; log axioms are used only on positive inputs. -/
theorem kl_nonneg (lg : R → R)
    (hpoint : ∀ {r s : R}, 0 < r → 0 < s → r-s ≤ r*(lg r-lg s))
    (w q : B → R) (hw : Mass w) (hq : Mass q) (hpos : ∀ y, 0 < q y) :
    0 ≤ kl lg w q := by
  have he (y : B) : w y - q y ≤ w y * (lg (w y) - lg (q y)) := by
    rcases eq_or_lt_of_le (hw.1 y) with heq | hlt
    · rw [← heq, zero_mul, zero_sub]
      exact neg_nonpos.mpr ((hq.1) y)
    · exact hpoint hlt (hpos y)
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset B)) => he y)
  simpa [kl, Finset.sum_sub_distrib, hw.2, hq.2] using hs

def CapacityAt (lg : R → R) (W : A → B → R) (r : R) : Prop :=
  (∀ p : A → R, Mass p → mutualInfo lg p W ≤ r) ∧
  ∃ p : A → R, Mass p ∧ mutualInfo lg p W = r

theorem information_radius_certificate (lg : R → R)
    (hpoint : ∀ {r s : R}, 0 < r → 0 < s → r-s ≤ r*(lg r-lg s))
    (W : A → B → R) (hW : ∀ x, Mass (W x)) (q : B → R) (hq : Mass q)
    (hpos : ∀ y, 0 < q y) (r : R) (hbound : ∀ x, kl lg (W x) q ≤ r)
    (p₀ : A → R) (hp₀ : Mass p₀) (hout : marginal p₀ W = q)
    (htie : ∀ x, p₀ x ≠ 0 → kl lg (W x) q = r) : CapacityAt lg W r := by
  constructor
  · intro p hp
    have hk := kl_nonneg lg hpoint (marginal p W) q (marginal_mass p W hp hW) hq hpos
    have hb : (∑ x, p x * kl lg (W x) q) ≤ r := calc
      _ ≤ ∑ x, p x * r := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hbound x) (hp.1 x))
      _ = r := by rw [← Finset.sum_mul, hp.2, one_mul]
    rw [radius_identity] at hb
    linarith
  · refine ⟨p₀,hp₀,?_⟩
    have ht : (∑ x, p₀ x * kl lg (W x) q) = r := calc
      _ = ∑ x, p₀ x * r := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : p₀ x = 0
        · simp [hx]
        · rw [htie x hx]
      _ = r := by rw [← Finset.sum_mul, hp₀.2, one_mul]
    rw [radius_identity, hout] at ht
    simpa [kl] using ht

#print axioms marginal_mass
#print axioms radius_identity
#print axioms kl_nonneg
#print axioms information_radius_certificate
end FiniteInfoRadius


namespace FiniteInfoRadius

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def row4 (a b c d : R) : Fin 4 → R :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem row4_mass (a b c d : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=1) : Mass (row4 a b c d) := by
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i <;> assumption
  · simp [Fin.sum_univ_succ, row4]
    linarith

theorem kl_row4 (lg : R → R) (a b d t u v : R) (hs : d+t+u+v=1) :
    kl lg (row4 d t u v) (row4 a b b a) =
      -lg a - ent lg (row4 d t u v) + (lg a-lg b)*(t+u) := by
  have hsum : (d+t+u+v)*lg a = lg a := by rw [hs, one_mul]
  simp [kl, ent, Fin.sum_univ_succ, row4]
  nlinarith only [hsum]

theorem coalesced_entropy (lg : R → R)
    (hlog : ∀ {x y}, 0 < x → x ≤ y → lg x ≤ lg y)
    (d t u v : R) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      ent lg (row4 d (t+u) 0 v) ≤ ent lg (row4 d t u v) := by
  have h (x : R) (hx : 0 ≤ x) (hxs : x ≤ t+u) : x * lg x ≤ x * lg (t+u) := by
    rcases eq_or_lt_of_le hx with hz|hp
    · rw [← hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hlog hp hxs) hx
  have ht' := h t ht (le_add_of_nonneg_right hu)
  have hu' := h u hu (le_add_of_nonneg_left ht)
  simp [ent, Fin.sum_univ_succ, row4, add_mul]
  linarith

theorem row_coalescence_bound (lg : R → R)
    (hlog : ∀ {x y}, 0 < x → x ≤ y → lg x ≤ lg y)
    (a b d t u v : R) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : d+t+u+v=1)
    (hcol : (lg a-lg b)*(t+u) ≤ ent lg (row4 d (t+u) 0 v)) :
    kl lg (row4 d t u v) (row4 a b b a) ≤ -lg a := by
  rw [kl_row4 lg a b d t u v hs]
  have h := coalesced_entropy lg hlog d t u v ht hu
  linarith

#print axioms kl_row4
#print axioms coalesced_entropy
#print axioms row_coalescence_bound
end FiniteInfoRadius


namespace FiniteInfoRadius
open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]

noncomputable def pushed (f : C → A) (p : C → R) (x : A) : R :=
  open Classical in ∑ i, if f i = x then p i else 0

theorem pushed_mass (f : C → A) (p : C → R) (hp : Mass p) : Mass (pushed f p) := by
  classical
  constructor
  · intro x
    exact Finset.sum_nonneg (fun i _ => by split <;> simp [hp.1 i])
  · unfold pushed
    rw [Finset.sum_comm]
    simpa using hp.2

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype B] in
theorem marginal_pushed (f : C → A) (p : C → R) (W : A → B → R) :
    marginal (pushed f p) W = marginal p (fun i => W (f i)) := by
  classical
  funext y
  simp_rw [marginal, pushed, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [IsStrictOrderedRing R] [Fintype A] in
theorem pushed_support (f : C → A) (p : C → R) (x : A)
    (hp : pushed f p x ≠ 0) : ∃ i, f i = x ∧ p i ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hp
  apply Finset.sum_eq_zero
  intro i _
  by_cases he : f i = x
  · simp [he, h i he]
  · simp [he]

def witnessRows (u v s : R) : Fin 4 → Fin 4 → R :=
  Fin.cases (row4 1 0 0 0)
    (Fin.cases (row4 u s 0 v)
      (Fin.cases (row4 v 0 s u) (fun _ => row4 0 0 0 1)))

def witnessPrior (h : R) : Fin 4 → R := row4 (1/2-h) h h (1/2-h)

theorem witnessPrior_mass (h : R) (h0 : 0 ≤ h) (hhalf : h ≤ 1/2) :
    Mass (witnessPrior h) := by
  unfold witnessPrior
  apply row4_mass <;> linarith

theorem witness_marginal (u v s a b h : R)
    (hs : u+v+s=1) (hQ : a+b=1/2) (hw : h*s=b) :
    marginal (witnessPrior h) (witnessRows u v s) = row4 a b b a := by
  funext y
  fin_cases y <;> simp [marginal, Fin.sum_univ_succ, witnessPrior, witnessRows, row4]
  · nlinarith only [hQ,hw,show h*(u+v+s)=h by rw [hs,mul_one]]
  · change (2⁻¹-h)*0 + (h*s + (h*0 + (2⁻¹-h)*0)) = b
    simp [hw]
  · change (2⁻¹-h)*0 + (h*0 + (h*s + (2⁻¹-h)*0)) = b
    simp [hw]
  · change (2⁻¹-h)*0 + (h*v + (h*u + (2⁻¹-h)*1)) = a
    nlinarith only [hQ,hw,show h*(u+v+s)=h by rw [hs,mul_one]]
  
theorem witness_ties (lg : R → R) (u v s a b : R)
    (h1 : lg 1 = 0) (hs : u+v+s=1)
    (he : ent lg (row4 u s 0 v) = (lg a-lg b)*s) :
    ∀ i, kl lg (witnessRows u v s i) (row4 a b b a) = -lg a := by
  have he' : ent lg (row4 v 0 s u) = ent lg (row4 u s 0 v) := by
    simp [ent, Fin.sum_univ_succ, row4]
    ring
  have hf (d t u v : R) (h : d+t+u+v=1) := kl_row4 lg a b d t u v h
  intro i
  fin_cases i
  · change kl lg (row4 1 0 0 0) (row4 a b b a) = -lg a
    simp [kl, Fin.sum_univ_succ, row4, h1]
  · change kl lg (row4 u s 0 v) (row4 a b b a) = -lg a
    rw [hf u s 0 v (by linarith), he]
    ring
  · change kl lg (row4 v 0 s u) (row4 a b b a) = -lg a
    rw [hf v 0 s u (by linarith), he', he]
    ring
  · change kl lg (row4 0 0 0 1) (row4 a b b a) = -lg a
    simp [kl, Fin.sum_univ_succ, row4, h1]

/-- Four witnesses suffice to certify the two-survivor channel once its scalar entropy ratios and
dual constants have been checked. Neither the finite alphabet nor witness distinctness is assumed
syntactically: the four prior weights are pushed onto the stated input words. -/
theorem four_witness_certificate (lg : R → R)
    (hpoint : ∀ {r t : R}, 0 < r → 0 < t → r-t ≤ r*(lg r-lg t))
    (hlog : ∀ {x y : R}, 0 < x → x ≤ y → lg x ≤ lg y)
    (h1 : lg 1 = 0)
    (W : A → Fin 4 → R) (hW : ∀ x, Mass (W x))
    (a b : R) (ha : 0<a) (hb : 0<b) (hQ : a+b=1/2)
    (hshape : ∀ x, ∃ d t u v : R, W x = row4 d t u v ∧ 0 ≤ t ∧ 0 ≤ u ∧
      d+t+u+v=1 ∧ (lg a-lg b)*(t+u) ≤ ent lg (row4 d (t+u) 0 v))
    (u v s h : R) (hs : u+v+s=1) (he : ent lg (row4 u s 0 v) = (lg a-lg b)*s)
    (h0 : 0≤h) (hhalf : h≤1/2) (hw : h*s=b)
    (f : Fin 4 → A) (hf : ∀ i, W (f i) = witnessRows u v s i) :
    CapacityAt lg W (-lg a) := by
  have hbnd : ∀ x, kl lg (W x) (row4 a b b a) ≤ -lg a := by
    intro x
    rcases hshape x with ⟨d,t,u',v',hrow,ht,hu,hm,hcol⟩
    rw [hrow]
    exact row_coalescence_bound lg hlog a b d t u' v' ht hu hm hcol
  have hmass : Mass (row4 a b b a) :=
    row4_mass a b b a ha.le hb.le hb.le ha.le (by linarith)
  have hpos : ∀ i, 0<row4 a b b a i := by
    intro i
    fin_cases i <;> assumption
  have hp := witnessPrior_mass h h0 hhalf
  refine information_radius_certificate lg hpoint W hW _ hmass hpos _ hbnd
    (pushed f (witnessPrior h)) (pushed_mass f _ hp) ?_ ?_
  · rw [marginal_pushed]
    simp_rw [hf]
    exact witness_marginal u v s a b h hs hQ hw
  · intro x hx
    rcases pushed_support f _ x hx with ⟨i,hi,_⟩
    rw [← hi, hf]
    exact witness_ties lg u v s a b h1 hs he i

#print axioms pushed_mass
#print axioms marginal_pushed
#print axioms witness_marginal
#print axioms witness_ties
#print axioms four_witness_certificate
end FiniteInfoRadius


namespace FiniteInfoRadius

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two scalar log laws needed for the Gibbs proof.  They are
Real.log_div and Real.log_le_sub_one_of_pos for the natural logarithm. -/
theorem gibbs_scalar_from_log (lg : R → R)
    (hquot : ∀ {x y : R}, 0 < x → 0 < y → lg (x/y) = lg x-lg y)
    (hsmall : ∀ {x : R}, 0 < x → lg x ≤ x-1)
    {x y : R} (hx : 0<x) (hy : 0<y) : x-y ≤ x*(lg x-lg y) := by
  have hg := mul_le_mul_of_nonneg_left (hsmall (div_pos hy hx)) hx.le
  rw [hquot hy hx, mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at hg
  linarith

theorem coalesced_entropy_ge_term (lg : R → R)
    (hlog : ∀ {x y : R}, 0 < x → x≤y → lg x≤lg y) (h1 : lg 1=0)
    (u v s : R) (hu : 0≤u) (hv : 0≤v) (hs0 : 0≤s) (hs : u+v+s=1) :
    -s*lg s ≤ ent lg (row4 u s 0 v) := by
  have hl (x:R) (hx : 0≤x) (hx1 : x≤1) : x*lg x ≤ 0 := by
    rcases eq_or_lt_of_le hx with hz|hp
    · simp [←hz]
    · have hh := mul_le_mul_of_nonneg_left (hlog hp hx1) hx
      simpa [h1] using hh
  have hu0 := hl u hu (by linarith)
  have hv0 := hl v hv (by linarith)
  simp [ent, Fin.sum_univ_succ, row4]
  linarith

/-- If the input-shape entropy equality fixes the log ratio, the required prior
weight bound follows, rather than being a separate optimization hypothesis. -/
theorem exact_weight_of_entropy_ratio (lg : R → R)
    (hlog : ∀ {x y : R}, 0 < x → 0<y → (lg x≤lg y ↔ x≤y))
    (hquot : ∀ {x y : R}, 0 < x → 0<y → lg (x/y)=lg x-lg y)
    (h1 : lg 1=0)
    (u v s a b : R) (hu : 0≤u) (hv : 0≤v) (hs0 : 0<s) (hs : u+v+s=1)
    (ha : 0<a) (hb : 0<b) (hh : a+b=1/2)
    (hr : ent lg (row4 u s 0 v)=(lg a-lg b)*s) :
    ∃ h : R, 0≤h ∧ h≤1/2 ∧ h*s=b := by
  have alent {x y : R} (hx : 0<x) (hxy : x≤y) : lg x≤lg y :=
    (hlog hx (hx.trans_le hxy)).2 hxy
  have he := coalesced_entropy_ge_term lg alent h1 u v s hu hv hs0.le hs
  rw [hr] at he
  have hl : lg (b/a) ≤ lg s := by
    rw [hquot hb ha]
    by_contra h
    have hx := mul_lt_mul_of_pos_right (lt_of_not_ge h) hs0
    nlinarith
  have hba := (hlog (div_pos hb ha) hs0).1 hl
  have hb' := mul_le_mul_of_nonneg_right hba ha.le
  rw [div_mul_cancel₀ _ ha.ne'] at hb'
  have hs' : a*s ≤ (1/2)*s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
  let h := b/s
  have heq : h*s=b := div_mul_cancel₀ _ hs0.ne'
  refine ⟨h,div_nonneg hb.le hs0.le,?_,heq⟩
  by_contra hbad
  have hd := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hs0
  linarith

#print axioms gibbs_scalar_from_log
#print axioms exact_weight_of_entropy_ratio

end FiniteInfoRadius

namespace DeletionTwo

open FiniteInfoRadius

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def normalizedCount (n k : ℕ) : R := (k:R) / ((n.choose 2 : ℕ) : R)

def uniformChannel (n : ℕ) (w : Word n) : Fin 4 → R :=
  row4 (normalizedCount n (rowCount w (false,false)))
    (normalizedCount n (rowCount w (false,true)))
    (normalizedCount n (rowCount w (true,false)))
    (normalizedCount n (rowCount w (true,true)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem normalized_add (n x y : ℕ) :
    (normalizedCount n (x+y) : R) = normalizedCount n x + normalizedCount n y := by
  simp [normalizedCount, add_div]

theorem normalized_nonneg (n k : ℕ) : 0≤ (normalizedCount n k : R) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalized_full (n : ℕ) (hn : 2≤n) :
    (normalizedCount n (n.choose 2) : R) = 1 := by
  have hp : (0:R)< ((n.choose 2 : ℕ) : R) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  simp [normalizedCount, hp.ne']

theorem uniformChannel_mass (n : ℕ) (hn : 2≤n) (w : Word n) : Mass (uniformChannel n w : Fin 4 → R) := by
  refine row4_mass _ _ _ _ (normalized_nonneg _ _) (normalized_nonneg _ _)
    (normalized_nonneg _ _) (normalized_nonneg _ _) ?_
  rw [← normalized_add, ← normalized_add, ← normalized_add, rowCount_sum,
    normalized_full (R:=R) n hn]

theorem channel_constant_false (n : ℕ) (hn : 2≤n) :
    (uniformChannel n (fun _ => false) : Fin 4→R) = row4 1 0 0 0 := by
  have hr (s : ↥(samples n)) : sampleWord (fun _ => false) s = (false,false) := rfl
  have hp : (0:R)< ((n.choose 2 : ℕ) : R) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  simp [uniformChannel, rowCount, hr, Finset.card_attach, sample_card, normalizedCount, hp.ne']

theorem channel_constant_true (n : ℕ) (hn : 2≤n) :
    (uniformChannel n (fun _ => true) : Fin 4→R) = row4 0 0 0 1 := by
  have hr (s : ↥(samples n)) : sampleWord (fun _ => true) s = (true,true) := rfl
  have hp : (0:R)< ((n.choose 2 : ℕ) : R) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  simp [uniformChannel, rowCount, hr, Finset.card_attach, sample_card, normalizedCount, hp.ne']

def playerWords (n j : ℕ) : Fin 4 → Word n :=
  Fin.cases (fun _ => false)
    (Fin.cases (sortedN n j) (Fin.cases (complemented (sortedN n j)) (fun _ _ => true)))

def witnessU (n j : ℕ) : R := normalizedCount n ((n-j).choose 2)
def witnessV (n j : ℕ) : R := normalizedCount n (j.choose 2)
def witnessS (n j : ℕ) : R := normalizedCount n ((n-j)*j)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sorted_exact_row (n j : ℕ) (hj : j≤n) :
    (uniformChannel n (sortedN n j) : Fin 4→R) =
      row4 (witnessU n j) (witnessS n j) 0 (witnessV n j) := by
  have hr := rowCount_reverse_eq_zero (sortedN n j) (sortedN_monotone n j)
  have hm := rowCount_mixed (sortedN n j)
  rw [hr, Nat.add_zero, sortedN_false_card n j hj, sortedN_true_card n j hj] at hm
  simp [uniformChannel, witnessU, witnessV, witnessS, rowCount_diagonal, hm, hr,
    sortedN_false_card n j hj, sortedN_true_card n j hj, normalizedCount]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sorted_complement_exact (n j : ℕ) (hj : j≤n) :
    (uniformChannel n (complemented (sortedN n j)) : Fin 4→R) =
      row4 (witnessV n j) 0 (witnessS n j) (witnessU n j) := by
  have hr := rowCount_reverse_eq_zero (sortedN n j) (sortedN_monotone n j)
  have hm := rowCount_mixed (sortedN n j)
  rw [hr, Nat.add_zero, sortedN_false_card n j hj, sortedN_true_card n j hj] at hm
  simp only [uniformChannel, rowCount_complement]
  simp [witnessU, witnessV, witnessS, rowCount_diagonal, hm, hr,
    sortedN_false_card n j hj, sortedN_true_card n j hj, normalizedCount]

open FiniteInfoRadius in
/-- Exact finite two-retention optimization conditional only on the scalar dominance and tie
of the distinguished count, and the three inherited natural-log laws. -/
theorem uniformChannel_optimal_from_entropy (n j : ℕ) (hn : 2≤n) (hj : 0<j) (hj' : j<n)
    (lg : R → R)
    (hlog : ∀ {x y : R}, 0<x → 0<y → (lg x≤lg y ↔ x≤y))
    (hquot : ∀ {x y : R}, 0<x → 0<y → lg (x/y)=lg x-lg y)
    (hsmall : ∀ {x : R}, 0<x → lg x≤x-1) (h1 : lg 1=0)
    (a b : R) (ha : 0<a) (hb : 0<b) (hQ : a+b=1/2)
    (hdom : ∀ k ≤ n, (lg a-lg b)*witnessS n k ≤
      ent lg (row4 (witnessU n k) (witnessS n k) 0 (witnessV n k)))
    (htie : ent lg (row4 (witnessU n j) (witnessS n j) 0 (witnessV n j)) =
      (lg a-lg b)*witnessS n j) :
    CapacityAt lg (uniformChannel n) (-lg a) := by
  let u : R := witnessU n j
  let v : R := witnessV n j
  let s : R := witnessS n j
  have hS : 0<s := by
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) hj)
    · exact Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hsum : u+v+s=1 := by
    have hz : n-j+j=n := by omega
    unfold u v s witnessU witnessV witnessS
    rw [←normalized_add, ←normalized_add, ←choose_add_two, hz, normalized_full (R:=R) n hn]
  have h := exact_weight_of_entropy_ratio lg hlog hquot h1 u v s a b
    (normalized_nonneg _ _) (normalized_nonneg _ _) hS hsum ha hb hQ htie
  rcases h with ⟨h,h0,hhalf,hw⟩
  have hmono : ∀ {x y : R}, 0<x → x≤y → lg x≤lg y :=
    fun hx hxy => (hlog hx (hx.trans_le hxy)).2 hxy
  refine four_witness_certificate lg (gibbs_scalar_from_log lg hquot hsmall) hmono h1
    (uniformChannel n) (uniformChannel_mass n hn) a b ha hb hQ ?_ u v s h hsum htie
    h0 hhalf hw (playerWords n j) ?_
  · intro w
    let k := (positions w true).card
    have hcard := positions_card_sum w
    have hk : k≤n := by omega
    have hkz : (positions w false).card = n-k := by omega
    let d : R := normalizedCount n (rowCount w (false,false))
    let t : R := normalizedCount n (rowCount w (false,true))
    let r : R := normalizedCount n (rowCount w (true,false))
    let e : R := normalizedCount n (rowCount w (true,true))
    refine ⟨d,t,r,e,rfl,normalized_nonneg _ _,normalized_nonneg _ _,?_,?_⟩
    · unfold d t r e
      rw [←normalized_add, ←normalized_add, ←normalized_add, rowCount_sum, normalized_full (R:=R) n hn]
    · have hc : t+r=witnessS n k := by
        unfold t r witnessS
        rw [←normalized_add, rowCount_mixed, hkz]
      have hd : d=witnessU n k := by
        unfold d witnessU
        rw [rowCount_diagonal, hkz]
      have he : e=witnessV n k := by
        unfold e witnessV
        rw [rowCount_diagonal]
      rw [hc,hd,he]
      exact hdom k hk
  · intro i
    fin_cases i
    · exact channel_constant_false n hn
    · exact sorted_exact_row n j hj'.le
    · exact sorted_complement_exact n j hj'.le
    · exact channel_constant_true n hn

#print axioms uniformChannel_mass
#print axioms uniformChannel_optimal_from_entropy
end DeletionTwo


namespace DeletionTwo

open FiniteInfoRadius

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def countEntropy (lg : R → R) (n j : ℕ) : R :=
  ent lg (row4 (witnessU n j) (witnessS n j) 0 (witnessV n j))

def entropyRatio (lg : R → R) (n j : ℕ) : R :=
  countEntropy lg n j / witnessS n j

def interiorCounts (n : ℕ) := (Finset.range n).filter (fun j => 0<j)

theorem witnessS_positive (n j : ℕ) (hn : 2≤n) (hj : 0<j) (hj' : j<n) :
    0<(witnessS n j : R) := by
  apply div_pos
  · exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) hj)
  · exact Nat.cast_pos.mpr (Nat.choose_pos hn)

theorem endpoint_entropy (lg : R → R) (h1 : lg 1=0) (n : ℕ) (hn : 2≤n) :
    countEntropy lg n 0=0 ∧ countEntropy lg n n=0 := by
  have ho : (0:R)< ((n.choose 2 : ℕ) : R) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  constructor <;> simp [countEntropy, ent, witnessU, witnessV, witnessS, normalizedCount,
    Fin.sum_univ_succ, row4, ho.ne', h1]

/-- Exact finite two-survivor capacity via a scalar minimum over the interior
Hamming weights. The real-log instance needs only the usual named log lemmas,
not a new analytic property of the channel. -/
theorem capacity_at_minimum_ratio
    (lg : R → R)
    (hlog : ∀ {x y : R}, 0<x → 0<y → (lg x≤lg y ↔ x≤y))
    (hquot : ∀ {x y : R}, 0<x → 0<y → lg (x/y)=lg x-lg y)
    (hsmall : ∀ {x : R}, 0<x → lg x≤x-1) (h1 : lg 1=0)
    (honto : ∀ x:R, ∃ r:R, 0<r ∧ lg r=x)
    (n : ℕ) (hn : 2≤n) (j : ℕ) (hj : 0<j) (hj' : j<n)
    (hmin : ∀ k, 0<k → k<n → entropyRatio lg n j ≤ entropyRatio lg n k) :
    ∃ r : R, 0<r ∧ lg r = -entropyRatio lg n j ∧
      CapacityAt lg (uniformChannel n) (lg (2*(1+r))) := by
  let ratio := entropyRatio lg n j
  rcases honto (-ratio) with ⟨r,hr,hlogr⟩
  refine ⟨r,hr,hlogr,?_⟩
  let m : R := 2*(1+r)
  have hm : 0<m := mul_pos (by norm_num) (by linarith)
  let a : R := 1/m
  let b : R := a*r
  have ha : 0<a := div_pos zero_lt_one hm
  have hb : 0<b := mul_pos ha hr
  have hma : a*m=1 := div_mul_cancel₀ _ hm.ne'
  have hab : a+b=1/2 := by
    unfold b
    have haux : a*m=2*(a+a*r) := by unfold m; ring
    nlinarith [hma, haux]
  have hbr : b/a=r := by
    unfold b
    rw [mul_comm a r, mul_div_cancel_right₀ _ ha.ne']
  have hR : lg a-lg b=ratio := by
    have hp := hquot hb ha
    rw [hbr,hlogr] at hp
    linarith
  have hradius : -lg a=lg m := by
    change -lg (1/m)=lg m
    rw [hquot zero_lt_one hm,h1,zero_sub,neg_neg]
  have hdom : ∀ k≤n, (lg a-lg b)*witnessS n k ≤ countEntropy lg n k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0|hkp
    · subst k
      rw [(endpoint_entropy lg h1 n hn).1]
      simp [witnessS,normalizedCount]
    · rcases lt_or_eq_of_le hk with hkl|hkn
      · have hs := witnessS_positive (R:=R) n k hn hkp hkl
        rw [hR]
        have hmul := mul_le_mul_of_nonneg_right (hmin k hkp hkl) hs.le
        unfold entropyRatio at hmul
        rw [div_mul_cancel₀ _ hs.ne'] at hmul
        exact hmul
      · subst k
        rw [(endpoint_entropy lg h1 n hn).2]
        simp [witnessS,normalizedCount]
  have htie : countEntropy lg n j = (lg a-lg b)*witnessS n j := by
    rw [hR]
    exact (div_mul_cancel₀ _ (witnessS_positive (R:=R) n j hn hj hj').ne').symm
  rw [←hradius]
  exact uniformChannel_optimal_from_entropy n j hn hj hj' lg hlog hquot hsmall h1
    a b ha hb hab hdom htie

theorem capacity_via_finite_minimum
    (lg : R → R)
    (hlog : ∀ {x y : R}, 0<x → 0<y → (lg x≤lg y ↔ x≤y))
    (hquot : ∀ {x y : R}, 0<x → 0<y → lg (x/y)=lg x-lg y)
    (hsmall : ∀ {x : R}, 0<x → lg x≤x-1) (h1 : lg 1=0)
    (honto : ∀ x:R, ∃ r:R, 0<r ∧ lg r=x)
    (n : ℕ) (hn : 2≤n) :
    ∃ j ∈ interiorCounts n, (∀ k ∈ interiorCounts n, entropyRatio lg n j ≤ entropyRatio lg n k) ∧
      ∃ r : R, 0<r ∧ lg r = -entropyRatio lg n j ∧
        CapacityAt lg (uniformChannel n) (lg (2*(1+r))) := by
  have hm : (interiorCounts n).Nonempty := ⟨1, by simp [interiorCounts]; omega⟩
  rcases Finset.exists_min_image (interiorCounts n) (entropyRatio lg n) hm with ⟨j,hj,hmin⟩
  have hc (k : ℕ) : k ∈ interiorCounts n ↔ k<n ∧ 0<k := by simp [interiorCounts]
  refine ⟨j,hj,hmin,?_⟩
  exact capacity_at_minimum_ratio lg hlog hquot hsmall h1 honto n hn j
    ((hc j).mp hj).2 ((hc j).mp hj).1 (fun k hkp hkn => hmin k ((hc k).mpr ⟨hkn,hkp⟩))

#print axioms capacity_at_minimum_ratio
#print axioms capacity_via_finite_minimum
end DeletionTwo
