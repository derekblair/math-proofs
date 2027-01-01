import MathProofs.HasseJump.AnnotationMaximum

/-! # One degree for all palettes in the cardinality queries

This charges the named tape, including route generation. The caller
supplies the shared numerical packet. Its size is absorbed in a factor
depending on the palette times a fixed power of the other dimensions.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open HasseTreedepth Param
open Frontier.Transfer (listBudget)

def allowance (k : ℕ) := reportSize k + 2^(k*k)

private theorem list_poly {X : Type} {n d σ : X → ℕ} (hn : PolyIn n σ) (hd : PolyIn d σ) :
    PolyIn (fun x => listBudget (n x) (d x)) σ :=
  ((hn.mul hd).add hn).add (PolyIn.const 1)

theorem budget_poly {X : Type} {k n s b σ : X → ℕ}
    (hk : PolyIn (fun x => allowance (k x)) σ) (hn : PolyIn n σ)
    (hs : PolyIn s σ) (hb : PolyIn b σ) :
    PolyIn (fun x => budget (k x) (n x) (s x) (b x)) σ := by
  have rows : PolyIn (fun x => reportSize (k x)) σ :=
    hk.mono fun _ => Nat.le_add_right _ _
  have panels : PolyIn (fun x => 2^(k x*k x)) σ :=
    hk.mono fun _ => Nat.le_add_left _ _
  have z := ((PolyIn.const 4).add (rows.mul (hn.add (PolyIn.const 1)))).add panels
  have m := (z.mul z).mul (z.mul z)
  have l := ((PolyIn.const 2).mul m).mul ((PolyIn.const 6).mul hs)
  have d := hs.mul ((((PolyIn.const 2).mul hb).mul hb).add (PolyIn.const 2))
  have mask := list_poly d (PolyIn.const 5)
  have prog := list_poly l (list_poly m ((mask.add ((PolyIn.const 2).mul l)).add (PolyIn.const 6)))
  have root := list_poly z ((l.add hn).add (PolyIn.const 8))
  exact ((d.add (PolyIn.const 1)).add ((prog.add root).add (PolyIn.const 1))).add (PolyIn.const 1)

variable {M : CostModel} {A B : Type} [Code A] [Code B]

def Uniform (M : CostModel) (f : Packet × A → B) : Prop :=
  ∃ (τ : Packet × A → ℕ) (g : ℕ → ℕ) (e : ℕ), M.Runs f τ ∧
    ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
      (ks : List K) (t : Term V K), (∀ i, i ∈ ks) → t.Valid → ∀ x : A,
      τ (prepare ks t,x) ≤ g (Fintype.card K) *
        (Fintype.card V + t.nodes + ks.length + csize x + 1)^e

private theorem split_power (c k n e : ℕ) :
    c * (n + allowance k + 1)^e ≤ c * (allowance k + 1)^e * (n+1)^e := by
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

theorem After.uniform {f : Packet × A → B} (h : After M f) : Uniform M f := by
  obtain ⟨τ,c,r,run,time⟩ := h
  let size : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun y =>
    y.2.1 + y.2.2.1 + y.2.2.2.1 + y.2.2.2.2 + allowance y.1
  have whole : PolyIn size size := PolyIn.self
  have k : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ × ℕ => allowance y.1) size := whole.mono fun _ => Nat.le_add_left _ _
  have n : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ × ℕ => y.2.1) size := whole.mono fun y => by dsimp [size]; omega
  have s : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ × ℕ => y.2.2.1) size := whole.mono fun y => by dsimp [size]; omega
  have b : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ × ℕ => y.2.2.2.1) size := whole.mono fun y => by dsimp [size]; omega
  have a : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ × ℕ => y.2.2.2.2) size := whole.mono fun y => by dsimp [size]; omega
  have core := ((budget_poly (k := Prod.fst) k n s b).add a).add (PolyIn.const 1)
  have outer : PolyIn (fun j : ℕ => c * (j+1)^r) (fun j => j) := ⟨c,r,fun _ => le_rfl⟩
  obtain ⟨C,e,bound⟩ := PolyIn.comp (f := fun y : ℕ × ℕ × ℕ × ℕ × ℕ =>
    budget y.1 y.2.1 y.2.2.1 y.2.2.2.1 + y.2.2.2.2 + 1) outer core
  refine ⟨τ,fun j => C * (allowance j + 1)^e,e,run,?_⟩
  intro V K _ _ _ _ ks t all valid x
  have le := bound (Fintype.card K,Fintype.card V,t.nodes,ks.length,csize x)
  exact ((time ks t all valid x).trans le).trans
    (split_power C (Fintype.card K) (Fintype.card V + t.nodes + ks.length + csize x) e)

theorem matrix_times (M : CostModel) :
    Uniform M Routes.rank ∧ Uniform M Routes.seek ∧ Uniform M Routes.optimal :=
  ⟨(Routes.size_times M).1.uniform,(Routes.size_times M).2.uniform,
    (after_packet Routes.pts_optimal).uniform⟩

end HasseJump.Clique.Verifier.Sparse.Circuit
