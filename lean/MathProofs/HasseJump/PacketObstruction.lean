import MathProofs.HasseJump.PacketDepth
import MathProofs.HasseJump.AnnotationProgram

/-! # The time needed to materialize a large directory

The lower bound concerns writers of packets in the specified format.
The entries can be arbitrary, and the writer may choose their order.
Only the length of the list matters.
-/

namespace HasseJump.Clique.Verifier.PacketDepth
open HasseTreedepth Param
open Sparse.Circuit (Packet)

theorem directory_depth (q : Packet) : q.2.2.length ≤ depth (enc q) := by
  obtain ⟨n,p,ys⟩ := q
  exact ((list_depth ys).trans (right (enc p) (enc ys))).trans
    (right (enc n) (enc (p,ys)))

variable {A : Type} [Code A] {f : A → Packet}

theorem directory_time {τ : A → ℕ} (run : treeModel.Runs f τ) :
    ∃ a c : ℕ, ∀ x, (f x).2.2.length ≤ csize x + a + c * (τ x + 1) := by
  obtain ⟨a,c,h⟩ := machine run
  exact ⟨a,c,fun x => (directory_depth (f x)).trans (h x)⟩

/-- Even a time guarantee restricted to this family is impossible.
Both the input and time coefficients can depend arbitrarily on k. -/
theorem obstruction {x : ℕ → ℕ → A} {g : ℕ → ℕ} {d : ℕ}
    (size : ∀ k m, csize (x k m) ≤ g k * (m+1)^d)
    (rows : ∀ k m, (m+1)^((k+1)*2) ≤ (f (x k m)).2.2.length) :
    ¬ ∃ (τ : A → ℕ) (h : ℕ → ℕ) (e : ℕ), treeModel.Runs f τ ∧
      ∀ k m, τ (x k m) ≤ h k * (m+1)^e := by
  rintro ⟨τ,h,e,run,time⟩
  obtain ⟨a,c,bound⟩ := directory_time run
  let k := d+e
  let m := g k + a + c * (h k + 1)
  let s := (m+1)^k
  have pos : 1 ≤ s := one_le_succ_pow _ _
  have input : csize (x k m) ≤ g k * s :=
    (size k m).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right _ _)))
  have steps : τ (x k m) + 1 ≤ (h k + 1) * s := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add ((time k m).trans
      (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left _ _)))) pos
  have upper : (m+1)^((k+1)*2) ≤ m*s := by
    refine ((rows k m).trans (bound (x k m))).trans ?_
    calc
      _ ≤ g k * s + a * s + c * ((h k + 1) * s) :=
        Nat.add_le_add (Nat.add_le_add input (Nat.le_mul_of_pos_right _ pos))
          (Nat.mul_le_mul_left _ steps)
      _ = m*s := by
        change _ = (g k + a + c * (h k + 1)) * s
        ring
  have lower : m*s < (m+1)^((k+1)*2) := by
    calc
      m*s < (m+1)*s := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) pos
      _ = (m+1)^(k+1) := by rw [pow_succ, Nat.mul_comm (m+1)]
      _ ≤ _ := succ_pow_le (by omega)
  exact lower.not_ge upper

theorem no_fpt {P : Parameterized} {x : ℕ → ℕ → P.I} {write : P.I → Packet}
    {g r s : ℕ → ℕ} {d b : ℕ}
    (size : ∀ k m, csize (x k m) ≤ g k * (m+1)^d)
    (rows : ∀ k m, (m+1)^((k+1)*2) ≤ (write (x k m)).2.2.length)
    (parameter : ∀ k m, P.param (x k m) ≤ r k)
    (input : ∀ k m, P.size (x k m) ≤ s k * (m+1)^b) :
    ¬ FPTComputable treeModel P write := by
  rintro ⟨τ,run,h,e,bound⟩
  refine obstruction (x := x) (f := write) size rows
    ⟨τ,fun k => Param.sup h (r k) * (s k + 1)^e,b*e,run,?_⟩
  intro k m
  exact (bound (x k m)).trans (query_bound h e (parameter k m) (input k m))

end HasseJump.Clique.Verifier.PacketDepth
