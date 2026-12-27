import MathProofs.HasseTreedepth.WeftCliqueWide

/-! # Counting with a parsimonious parameterized reduction

Use the bounded clause width definition of #W[1]. The width is fixed
outside the reduction. The weight is the only parameter. Counts refer
to sets of true variables in a declared finite universe.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param

structure Problem where
  base : Parameterized
  value : base.I → ℕ

def Problem.positive (P : Problem) : ParamProblem where
  toParameterized := P.base
  Yes x := 0 < P.value x

/-- Use the machine, parameter and size fields of the decision reduction.
Preservation of the integer is an additional obligation. -/
structure Parsimonious (M : CostModel) (P Q : Problem) where
  reduction : FPTReduction M P.positive Q.positive
  exactCount : ∀ x, P.value x = Q.value (reduction.map x)

variable {P Q R : Problem} {M : CostModel}

def Parsimonious.trans (f : Parsimonious M P Q) (g : Parsimonious M Q R) :
    Parsimonious M P R where
  reduction := f.reduction.trans g.reduction
  exactCount x := (f.exactCount x).trans (g.exactCount _)

def Parsimonious.ofMap (f : P.base.I → Q.base.I)
    (eq : ∀ x, P.value x = Q.value (f x))
    (run : FPTComputable M P.base f) (b : ℕ → ℕ)
    (param : ∀ x, Q.base.param (f x) ≤ b (P.base.param x))
    (size : FPTBound P.base fun x => Q.base.size (f x)) :
    Parsimonious M P Q where
  reduction := {
    map := f
    correct := fun x => show 0 < P.value x ↔ 0 < Q.value (f x) by rw [eq]
    computable := run
    paramBound := b
    param_le := param
    size_le := size }
  exactCount := eq

theorem pull_time (f : Parsimonious M P Q) {t : Q.base.I → ℕ}
    (h : FPTBound Q.base t) : FPTBound P.base (fun x => t (f.reduction.map x)) := by
  obtain ⟨a,e,ht⟩ := h
  obtain ⟨b,d,hs⟩ := f.reduction.size_le
  exact ⟨fun k => Param.sup a (f.reduction.paramBound k) * (b k + 1)^e,d*e,
    fun x => (ht _).trans (query_bound a e (f.reduction.param_le x) (hs x))⟩

theorem sum_time {B : Parameterized} {t u : B.I → ℕ}
    (ht : FPTBound B t) (hu : FPTBound B u) : FPTBound B fun x => t x + u x := by
  obtain ⟨a,d,h⟩ := ht
  obtain ⟨b,e,g⟩ := hu
  refine ⟨fun k => a k + b k,d+e,fun x => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((h x).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right d e))))
    ((g x).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left e d))))

theorem pull_count (f : Parsimonious M P Q) (h : FPTComputable M Q.base Q.value) :
    FPTComputable M P.base P.value := by
  obtain ⟨_,make,hm⟩ := f.reduction.computable
  obtain ⟨_,run,ht⟩ := h
  exact ⟨_,M.of_eq (M.comp make run) f.exactCount,sum_time hm (pull_time f ht)⟩

abbrev Rows := List (List Lit)
abbrev Data := ℕ × ℕ × Rows

def WellFormed (w n : ℕ) (rs : Rows) : Prop :=
  ∀ r ∈ rs, r.length ≤ w ∧ ∀ l ∈ r, l.v < n

abbrev Input (w : ℕ) := {q : Data // WellFormed w q.2.1 q.2.2}

instance {w : ℕ} : Code (Input w) := Code.via Subtype.val Subtype.val_injective

def bit {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : Bool :=
  if h : i < n then decide ((⟨i,h⟩ : Fin n) ∈ s) else false

theorem bit_val {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    bit s i.val = decide (i ∈ s) := by rw [bit,dif_pos i.isLt]

def Satisfies {n : ℕ} (rs : Rows) (s : Finset (Fin n)) : Prop :=
  (rs.all fun r => r.any (Lit.eval (bit s))) = true

abbrev Models (k n : ℕ) (rs : Rows) :=
  {s : Finset (Fin n) // s.card = k ∧ Satisfies rs s}

noncomputable def weighted (w : ℕ) : Problem where
  base := { I := Input w, size := csize, param := fun x => x.val.1 }
  value x := Nat.card (Models x.val.1 x.val.2.1 x.val.2.2)

def SharpW1 (M : CostModel) (P : Problem) : Prop :=
  ∃ w : ℕ, 1 ≤ w ∧ Nonempty (Parsimonious M P (weighted w))

abbrev Cliques {V : Type} (G : SimpleGraph V) (k : ℕ) :=
  {s : Finset V // G.IsNClique k s}

noncomputable def cliques : Problem where
  base := clique.toParameterized
  value q := Nat.card (Cliques q.1.graph q.2)

end HasseJump.WeightedCNF
