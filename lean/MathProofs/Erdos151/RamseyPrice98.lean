import MathProofs.Erdos151.RamseyLane98
import MathProofs.Erdos151.RamseyJoin97

/-! A simultaneous price check for each numbered table. Merge the nonzero
tests with the independent rows in mask order, then check the lower bound
with packed arithmetic. Success implies the original price hypotheses
without assuming that either input list is sorted. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Price98
open Weight97 Join97

def included : List (ℕ × ℕ) → Prices → Bool
  | [], ps => ps.isEmpty
  | _ :: _, [] => true
  | z :: zs, p :: ps =>
    if z.1 == p.1 && z.2 == p.2.1 then included zs ps else included zs (p :: ps)

variable {g : List ℕ} {ps : Prices} {b c : ℕ}

private theorem found {zs : List (ℕ × ℕ)} (ok : included zs ps = true) :
    ∀ p ∈ ps, (p.1,p.2.1) ∈ zs := by
  induction zs generalizing ps with
  | nil => cases ps <;> simp [included] at *
  | cons z zs ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      rw [included] at ok
      intro q i
      split at ok
      next eq =>
        rcases List.mem_cons.mp i with rfl|j
        · simp only [Bool.and_eq_true,beq_iff_eq] at eq
          exact List.mem_cons.mpr (.inl (Prod.ext eq.1.symm eq.2.symm))
        exact List.mem_cons_of_mem _ (ih ok q j)
      exact List.mem_cons_of_mem _ (ih ok q i)

theorem valid (ok : included (allRows g) ps = true) : validPrices g ps = true := by
  apply List.all_eq_true.mpr
  intro p i
  exact decide_eq_true (List.mem_filter.mpr ⟨found ok p i,beq_self_eq_true _⟩)

def check19 (g : List ℕ) (ps : Prices) (c b : ℕ) : Bool :=
  included (allRows g) ps && Lane98.check g ps c b &&
    decide (c*21 + allowance 6 ps < 5*b)

def check20 (g : List ℕ) (ps : Prices) (c b : ℕ) : Bool :=
  included (allRows g) ps && Lane98.check g ps c b &&
    decide (9*c ≤ b ∧ allowance 6 ps < 23*c)

def Good19 (g : List ℕ) : Prop :=
  g ∉ exceptions →
    ∃ ps c b, validPrices g ps = true ∧ lower g ps c b = true ∧ c*21 + allowance 6 ps < 5*b

def Good20 (g : List ℕ) : Prop :=
  ∃ ps c b, validPrices g ps = true ∧ lower g ps c b = true ∧ 9*c ≤ b ∧ allowance 6 ps < 23*c

theorem skip19 (g : List ℕ) (mem : g ∈ exceptions) : Good19 g :=
  fun out => (out mem).elim

theorem checked19 (ok : check19 g ps c b = true) : Good19 g := by
  simp only [check19,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun _ => ⟨ps,c,b,valid ok.1.1,Lane98.lower_of_check ok.1.2,ok.2⟩

theorem checked20 (ok : check20 g ps c b = true) : Good20 g := by
  simp only [check20,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ps,c,b,valid ok.1.1,Lane98.lower_of_check ok.1.2,ok.2⟩

def Batch (P : List ℕ → Prop) (gs : Family) : Prop := ∀ g ∈ gs, P g

variable {P : List ℕ → Prop} {gs hs : Family}

theorem Batch.nil : Batch P [] := fun _ i => (List.not_mem_nil i).elim

theorem Batch.cons (a : P g) (t : Batch P gs) : Batch P (g :: gs) := by
  intro x i
  rcases List.mem_cons.mp i with rfl|j
  · exact a
  exact t _ j

theorem Batch.append (a : Batch P gs) (t : Batch P hs) : Batch P (gs ++ hs) := by
  intro x i
  exact (List.mem_append.mp i).elim (a x) (t x)

theorem done19 (h : Batch Good19 family19_38) : priced19 := h

theorem done20 (h : Batch Good20 family20_45) : priced20 := h

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Price98
