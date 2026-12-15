import MathProofs.IdealRefresh.Model
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Tensorization for interleaved, copy-local views

The induction allows a joint final decoder, stopping early, and choosing
the next copy, site and table using the entire previous transcript. At a
node, only one factor of a product weight changes.
-/
namespace IdealRefresh
open Finset Function

def Site.time : Site → ℕ
  | .start => 0
  | .left => 1
  | .right => 2
  | .finish => 3

def clock (chronological : Bool) (s : Site) : ℕ :=
  if chronological then s.time else 0

variable {I : Type} [DecidableEq I]

/-- With the clock on, the time stamps are nondecreasing across all copies.
The availability sets enforce the one-use limit even with the clock off. -/
inductive Play (P : I → Rule) (chronological : Bool) :
    ℕ → (I → Finset Site) → ((I → World) → I → Key) → Prop where
  | stop {t S} (k : I → Key) : Play P chronological t S (fun _ => k)
  | ask {t S} (i : I) (s : Site) (f : Table)
      (ht : t ≤ clock chronological s) (hs : s ∈ S i) (hf : P i s f)
      (g : Bool → (I → World) → I → Key)
      (next : ∀ b, Play P chronological (clock chronological s)
        (update S i ((S i).erase s)) (g b)) :
      Play P chronological t S (fun w => g (answer s f (w i)) w)

def mass (u : World → ℕ) (g : World → Key) :=
  ∑ w, u w * hit (g w) (target w)

def keep (u : World → ℕ) (s : Site) (f : Table) (b : Bool) (w : World) :=
  if answer s f w = b then u w else 0

/-- Optimize over attainable counts in a bounded range. This avoids ever
constructing the set of all functions out of the 128 worlds. -/
noncomputable def counts (P : Rule) (S : Finset Site) (u : World → ℕ) : Finset ℕ := by
  classical
  exact (range ((∑ w, u w) + 1)).filter fun n => ∃ g, Local P S g ∧ n = mass u g

theorem mem_counts {P : Rule} {S : Finset Site} {u : World → ℕ} {n : ℕ} :
    n ∈ counts P S u ↔ ∃ g, Local P S g ∧ n = mass u g := by
  classical
  rw [counts, mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, _, he⟩
  rw [mem_range, Nat.lt_succ_iff, he, mass]
  exact sum_le_sum fun w _ => by unfold hit; split <;> simp

noncomputable def value (P : Rule) (S : Finset Site) (u : World → ℕ) :=
  (counts P S u).sup id

theorem mass_le {P : Rule} {S : Finset Site} {g : World → Key}
    (h : Local P S g) (u : World → ℕ) : mass u g ≤ value P S u :=
  le_sup (s := counts P S u) (f := id) (b := mass u g) (mem_counts.mpr ⟨g,h,rfl⟩)

theorem optimizer (P : Rule) (S : Finset Site) (u : World → ℕ) :
    ∃ g, Local P S g ∧ value P S u = mass u g := by
  have hn : (counts P S u).Nonempty :=
    ⟨_, mem_counts.mpr ⟨_, .stop (false, false), rfl⟩⟩
  obtain ⟨n,hn,he⟩ := exists_mem_eq_sup _ hn id
  apply mem_counts.mp
  rw [value, he]
  exact hn

theorem value_step {P : Rule} {S : Finset Site} {s : Site} {f : Table}
    (hs : s ∈ S) (hf : P s f) (u : World → ℕ) :
    (∑ b : Bool, value P (S.erase s) (keep u s f b)) ≤ value P S u := by
  choose g hg he using fun b => optimizer P (S.erase s) (keep u s f b)
  refine le_trans ?_ (mass_le (.ask s f hs hf g hg) u)
  simp only [he, mass]
  rw [Finset.sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun w _ => ?_
  simp [keep, ite_mul]

variable [Fintype I]

def jointMass (u : I → World → ℕ) (g : (I → World) → I → Key) :=
  ∑ w : I → World, ∏ i, u i (w i) * hit (g w i) (target (w i))

theorem independent_mass (u : I → World → ℕ) (g : I → World → Key) :
    jointMass u (fun w i => g i (w i)) = ∏ i, mass (u i) (g i) :=
  (Fintype.prod_sum (κ := fun _ : I => World)
    (fun i w => u i w * hit (g i w) (target w))).symm

private theorem split_mass (u : I → World → ℕ) (i : I) (s : Site) (f : Table)
    (g : Bool → (I → World) → I → Key) :
    jointMass u (fun w => g (answer s f (w i)) w) =
      ∑ b : Bool, jointMass (update u i (keep (u i) s f b)) (g b) := by
  unfold jointMass
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (answer s f (w i))]
  · refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      simp [keep]
    · rw [update_of_ne h]
  · intro b _ hb
    exact prod_eq_zero (mem_univ i) (by simp [keep, Ne.symm hb])
  · simp

private theorem product_step (P : I → Rule) (S : I → Finset Site) (u : I → World → ℕ)
    (i : I) (s : Site) (f : Table) (hs : s ∈ S i) (hf : P i s f) :
    (∑ b : Bool, ∏ j, value (P j) (update S i ((S i).erase s) j)
      (update u i (keep (u i) s f b) j)) ≤ ∏ j, value (P j) (S j) (u j) := by
  let rest := ∏ j ∈ univ.erase i, value (P j) (S j) (u j)
  calc
    _ = ∑ b : Bool, value (P i) ((S i).erase s) (keep (u i) s f b) * rest := by
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_prod_erase _ _ (mem_univ i), update_self, update_self]
      apply congrArg (fun x => value (P i) ((S i).erase s) (keep (u i) s f b) * x)
      exact prod_congr rfl fun j hj => by simp only [update_of_ne (mem_erase.mp hj).1]
    _ ≤ value (P i) (S i) (u i) * rest := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (value_step hs hf _)
    _ = _ := mul_prod_erase _ (fun j => value (P j) (S j) (u j)) (mem_univ i)

/-- No loss in the upper bound from allowing full interleaving. -/
theorem interleaved_le {P : I → Rule} {chronological : Bool}
    {t : ℕ} {S : I → Finset Site} {g : (I → World) → I → Key}
    (h : Play P chronological t S g) (u : I → World → ℕ) :
    jointMass u g ≤ ∏ i, value (P i) (S i) (u i) := by
  induction h generalizing u with
  | stop k =>
    rw [independent_mass u (fun i _ => k i)]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => mass_le (.stop (k i)) _
  | @ask t S i s f _ hs hf g _ ih =>
    rw [split_mass]
    exact (sum_le_sum fun b _ => ih b _).trans (product_step P S u i s f hs hf)

def wins (g : (I → World) → I → Key) : ℕ :=
  ∑ w : I → World, if g w = target ∘ w then 1 else 0

theorem wins_eq (g : (I → World) → I → Key) :
    wins g = jointMass (fun _ _ => 1) g := by
  unfold wins jointMass
  refine sum_congr rfl fun w _ => ?_
  simp only [hit, one_mul, Fintype.prod_boole, funext_iff, comp_apply]

theorem independent_wins (g : I → World → Key) :
    wins (fun w i => g i (w i)) = ∏ i, score (g i) := by
  rw [wins_eq, independent_mass]
  simp only [score, mass, one_mul]

theorem wins_le {P : I → Rule} {c : Bool} {g : (I → World) → I → Key}
    (h : Play P c 0 (fun _ => univ) g) {n : ℕ}
    (bound : ∀ i g, Local (P i) univ g → score g ≤ n) :
    wins g ≤ n ^ Fintype.card I := by
  rw [wins_eq]
  refine (interleaved_le h _).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
  obtain ⟨k,hk,he⟩ := optimizer (P i) univ (fun _ => 1)
  rw [he]
  simpa only [mass, one_mul, score] using bound i k hk

end IdealRefresh
