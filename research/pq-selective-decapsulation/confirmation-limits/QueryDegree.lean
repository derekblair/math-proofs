import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace ConfirmationBarrier

variable {A : Type*} [AddCommGroup A]

/-- Iterated Boolean finite difference; no norm, circuit or probabilistic premise. -/
def diff : (n : ℕ) → ((Fin n → Bool) → A) → A
  | 0, f => f (fun _ => false)
  | n+1, f => diff n (fun x => f (Fin.cons true x)) -
                 diff n (fun x => f (Fin.cons false x))

theorem diff_add (n : ℕ) (f g : (Fin n → Bool) → A) :
    diff n (fun x => f x + g x) = diff n f + diff n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diff, ih]
    abel

@[simp] theorem diff_zero (n : ℕ) : diff n (fun _ => (0:A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [diff, ih]

def blind {n : ℕ} (f : (Fin n → Bool) → A) (i : Fin n) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

theorem diff_blind (n : ℕ) (f : (Fin n → Bool) → A) (i : Fin n)
    (h : blind f i) : diff n f = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i h
    · intro h
      have hh : (fun x : Fin n → Bool => f (Fin.cons true x)) =
          (fun x : Fin n → Bool => f (Fin.cons false x)) := by
        funext x
        apply h
        intro j hj
        refine Fin.cases (fun h0 => (h0 rfl).elim) (fun a _ => ?_) j hj
        simp
      rw [diff, hh, sub_self]
    · intro h
      have step (b) : blind (fun x : Fin n → Bool => f (Fin.cons b x)) k := by
        intro x y hxy
        apply h
        intro j
        refine Fin.cases (fun _ => by simp) (fun a ha => ?_) j
        simpa using hxy a (fun e => ha (congrArg Fin.succ e))
      simp [diff, ih _ k (step true), ih _ k (step false)]

theorem diff_blind_sum {n : ℕ} (l : List ((Fin n → Bool) → A))
    (h : ∀ f ∈ l, ∃ i, blind f i) : diff n (fun x => (l.map (fun f => f x)).sum) = 0 := by
  induction l with
  | nil => exact diff_zero n
  | cons a l ih =>
    obtain ⟨i,hi⟩ := h a (by simp)
    simp only [List.map_cons, List.sum_cons, diff_add, diff_blind n a i hi,
      ih (fun f hf => h f (by simp [hf])), add_zero]

noncomputable def spike (n : ℕ) (v : A) (x : Fin n → Bool) : A :=
  open Classical in if x = fun _ => false then v else 0

theorem diff_spike_nonzero (n : ℕ) (v : A) (hv : v ≠ 0) :
    diff n (spike n v) ≠ 0 := by
  classical
  induction n with
  | zero =>
    simpa only [diff, spike, if_pos rfl, if_true] using hv
  | succ n ih =>
    have t : (fun x : Fin n → Bool => spike (n+1) v (Fin.cons true x)) =
        (fun _ => 0) := by
      funext x
      apply if_neg
      intro e
      have e0 := congrFun e 0
      simp at e0
    have f : (fun x : Fin n → Bool => spike (n+1) v (Fin.cons false x)) =
        spike n v := by
      funext x
      simp only [spike]
      congr 1
      apply propext
      constructor
      · intro e
        funext j
        simpa using congrFun e j.succ
      · intro e
        subst x
        funext j
        exact Fin.cases (by simp) (fun _ => by simp) j
    simpa [diff, t, f] using ih

theorem no_lower_degree_spike {n : ℕ} (v : A) (hv : v ≠ 0)
    (l : List ((Fin n → Bool) → A)) (h : ∀ f ∈ l, ∃ i, blind f i) :
    (fun x => (l.map (fun f => f x)).sum) ≠ spike n v := by
  intro e
  exact diff_spike_nonzero n v hv (e ▸ diff_blind_sum l h)

/-- Four candidates and 256-bit keys: compare the exact rational rejection
to 2⁻¹²⁸ by cross multiplying over naturals. -/
def fixedFaultBelow128 (tagBits : ℕ) : Prop :=
  let d := 2 ^ (tagBits + 256)
  let a := 2 ^ 256 - 1
  2 ^ 128 * (d^3 - (d-a)^3) ≤ d^3

set_option exponentiation.threshold 400 in
theorem fixed_fault_threshold_fixture :
    ¬ fixedFaultBelow128 128 ∧ ¬ fixedFaultBelow128 129 ∧
    fixedFaultBelow128 130 ∧ fixedFaultBelow128 136 := by
  unfold fixedFaultBelow128
  decide

#print axioms fixed_fault_threshold_fixture
#print axioms no_lower_degree_spike
end ConfirmationBarrier
