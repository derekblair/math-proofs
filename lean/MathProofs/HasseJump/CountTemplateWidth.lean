import MathProofs.HasseJump.CountTemplateCost
import MathProofs.HasseJump.AutomaticCost

/-! # Treewidth dependence of the work after preparation -/

namespace HasseJump.CountProgram.Guarded
open HasseTreedepth Param
open Frontier.Transfer (listBudget)
open Frontier.Transfer.Traversal (universeIndex width_factor)
open Binary (Word)
open Builder (capacity bagBound)
noncomputable section

theorem capacity_le (k : ℕ) : capacity k ≤ Q (k+1) := by
  have h : capacity k ≤ (k+4)^(2*k) := by
    rw [capacity,two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  have step : (k+4)^(2*k) ≤ Q k := by
    unfold Q
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (h.trans step).trans (Q_mono (Nat.le_succ k))

private theorem poly_list {A : Type} {a b s : A → ℕ} (x : PolyIn a s) (y : PolyIn b s) :
    PolyIn (fun i => listBudget (a i) (b i)) s :=
  ((x.mul y).add x).add (PolyIn.const 1)

private def scale (x : Poset × ℕ) :=
  Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + (x.1.code.N + x.2)

private theorem poly_budget :
    PolyIn (fun x : Poset × ℕ => templateBudget x.1 + x.2 + 4) scale := by
  have self : PolyIn scale scale := PolyIn.self
  have n : PolyIn (fun x : Poset × ℕ => x.1.code.N) scale :=
    self.mono fun x => (Nat.le_add_right _ x.2).trans (Nat.le_add_left _ _)
  have z : PolyIn (fun x : Poset × ℕ => x.2) scale :=
    self.mono fun x => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have a : PolyIn (fun x : Poset × ℕ => capacity (bagBound x.1)) scale :=
    self.mono fun x => (capacity_le (bagBound x.1)).trans (Nat.le_add_right _ _)
  have s := ((PolyIn.const 2).mul (((PolyIn.const 2).mul n).add (PolyIn.const 1))).mul a
  have d := ((a.mul (a.mul a)).add a).add (PolyIn.const 1)
  have g := poly_list (n.mul n) (PolyIn.const 5)
  have prog := poly_list s (poly_list d ((g.add ((PolyIn.const 2).mul s)).add (PolyIn.const 6)))
  have flags := poly_list a (s.add (PolyIn.const 5))
  have rest := (g.add ((prog.add flags).add (PolyIn.const 1))).add (PolyIn.const 1)
  exact ((((n.add (PolyIn.const 1)).add rest).add (PolyIn.const 1)).add z).add (PolyIn.const 4)

def factor (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  (w+2)^(73*(w+1))

private theorem charge (c d : ℕ) :
    ∃ C e : ℕ, ∀ (P : Poset) (z : ℕ),
      c * (templateBudget P + z + 4 + 1)^d ≤ C * (factor P * (P.code.N + z + 1))^e := by
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) (fun i => i) := ⟨c,d,fun _ => le_rfl⟩
  obtain ⟨C,e,h⟩ := PolyIn.comp
    (f := fun x : Poset × ℕ => templateBudget x.1 + x.2 + 4) outer poly_budget
  refine ⟨C,e,fun P z => (h (P,z)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  let w := treewidth (HasseAdj P.code.rel)
  let u := Q (universeIndex w)
  change u + (P.code.N + z) + 1 ≤ _
  refine le_trans ?_ (Nat.mul_le_mul_right (P.code.N + z + 1) (width_factor w))
  change _ ≤ (u+1) * (P.code.N + z + 1)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- An unconditional bound on the coded indexer, evaluated at the
prepared input. The template is part of that input. -/
theorem prepared_time (M : CostModel) :
    ∃ (t : Request → ℕ) (C e : ℕ), M.Runs (fun q : Request => index q.1 q.2.1 q.2.2) t ∧
      ∀ (P : Poset) (v : Sheets.Weight (Fin P.code.N)) (b : Bool) (w : Word),
        t (prepare P v,b,w) ≤ C * (factor P * (P.code.N + csize w + 1))^e := by
  obtain ⟨t,r,c,d,h⟩ := (pts_index (M := M)).1
  obtain ⟨C,e,bound⟩ := charge c d
  refine ⟨t,C,e,r,fun P v b w => (h _).trans (le_trans ?_ (bound P (csize w)))⟩
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)
  rw [csize_prod,csize_prod b w]
  have small := template_size P v
  have bit := csize_bool_le b
  omega

/-- On the original input the preparation cost is additive. -/
theorem width_time {A : Type} [Code A] {M : CostModel} (P : A → Poset)
    (v : ∀ x, Sheets.Weight (Fin (P x).code.N))
    {mode : A → Bool} {arg : A → Word} {τ : A → ℕ}
    (gen : M.Runs (fun x => prepare (P x) (v x)) τ)
    (b : PTS M mode) (a : PTS M arg) :
    ∃ C e : ℕ, M.Runs (fun x => index (prepare (P x) (v x)) (mode x) (arg x))
      (fun x => τ x + C * (factor (P x) * ((P x).code.N + csize x + 1))^e) := by
  obtain ⟨c,d,r⟩ := index_time P v gen b a
  obtain ⟨C,e,h⟩ := charge c d
  refine ⟨C,e,M.mono r fun x => Nat.add_le_add_left (le_trans ?_ (h (P x) (csize x))) _⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.le_add_right _ 4)) _)

end
end HasseJump.CountProgram.Guarded
