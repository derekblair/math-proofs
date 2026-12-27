import MathProofs.HasseJump.ExtremaProgramBounds
import MathProofs.HasseJump.ExtremaOptimum
import MathProofs.HasseJump.CountJobCost

/-! # Size and cost of using a compiled expression

The size includes each unary address and its degree. The running time
begins at the packet, excluding generation of the tables and instructions.
-/
namespace HasseJump.Extrema.Program
open Clique CountProgram HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)
open scoped Classical
noncomputable section

def budget (n k L : ℕ) :=
  let a := Extrema.capacity n k
  let s := 2*L*a
  (n+1) + (listBudget s (listBudget (fanIn n k) (2*s+5)) +
    listBudget (a+1) (s+n+4) + 1) + 1

private theorem size_of_bounds {n k L : ℕ} {p : Plan} {xs : Tags}
    (bound : Builder.Bounded p (fanIn n k))
    (len : p.length ≤ 2*L*Extrema.capacity n k)
    (count : xs.length ≤ Extrema.capacity n k + 1)
    (tags : ∀ e ∈ xs, e.1 ≤ p.length+1 ∧ e.2 ≤ n) :
    csize (n,p,xs) ≤ budget n k L := by
  have out : csize xs ≤ listBudget (Extrema.capacity n k + 1)
      (2*L*Extrema.capacity n k+n+4) := by
    apply listBudget_bound count
    intro e he
    obtain ⟨a,b⟩ := tags e he
    rw [csize_prod,csize_nat,csize_nat]
    omega
  simp only [budget,csize_prod,csize_nat]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (bound.size len) out) 1) _) 1

theorem prepare_size {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
    (t : Term V K) :
    csize (prepare t) ≤ budget (Fintype.card V) (Fintype.card K) t.nodes := by
  by_cases h : Nonempty V
  · letI : Nonempty V := h
    letI : Nonempty K := ⟨t.color (Classical.choice h)⟩
    obtain ⟨ok,len⟩ := assemble_bounds t (fun _ _ => False) false [] (by simp [Builder.Bounded])
    rw [List.length_nil,Nat.zero_add] at len
    rw [prepare,dite_eq_left h]
    unfold full
    refine size_of_bounds ok len ?_ ?_
    · rw [List.length_map]
      exact Nat.le_succ_of_le (layout_bound t false)
    · intro e he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have deg : u.2 ∈ Finset.range (Fintype.card V+1) :=
        (Finset.mem_product.mp (Finset.mem_toList.mp hu)).2
      exact ⟨Nat.sub_le _ _,Nat.le_of_lt_succ (Finset.mem_range.mp deg)⟩
  · letI : IsEmpty V := ⟨fun x => h ⟨x⟩⟩
    rw [prepare,dite_eq_right h,Fintype.card_eq_zero]
    refine size_of_bounds (by simp [Builder.Bounded]) (Nat.zero_le _) ?_ ?_
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · simp

/-- Additive scale for the order, expression length, stored views and
joint orders. The colour factors are independent of the vertex count. -/
def scale (n k L : ℕ) := n + L + (2*k+1)^(2*k) * 2^(2*k) + (4*k+1)^(4*k)

private abbrev Sizes := ℕ × ℕ × ℕ
private def inputSize (x : Sizes) := scale x.1 x.2.1 x.2.2

private theorem poly_list {a b : Sizes → ℕ} (p : PolyIn a inputSize) (q : PolyIn b inputSize) :
    PolyIn (fun x => listBudget (a x) (b x)) inputSize :=
  ((p.mul q).add p).add (PolyIn.const 1)

theorem poly_budget :
    PolyIn (fun x : ℕ × ℕ × ℕ => budget x.1 x.2.1 x.2.2)
      (fun x => scale x.1 x.2.1 x.2.2) := by
  have self : PolyIn inputSize inputSize := PolyIn.self
  have n : PolyIn (fun x : Sizes => x.1) inputSize :=
    self.mono fun x => by unfold inputSize scale; omega
  have L : PolyIn (fun x : Sizes => x.2.2) inputSize :=
    self.mono fun x => by unfold inputSize scale; omega
  have views : PolyIn (fun x : Sizes => (2*x.2.1+1)^(2*x.2.1) * 2^(2*x.2.1)) inputSize :=
    self.mono fun x => by unfold inputSize scale; omega
  have orders : PolyIn (fun x : Sizes => (4*x.2.1+1)^(4*x.2.1)) inputSize :=
    self.mono fun x => by unfold inputSize scale; omega
  have a := views.mul (n.add (PolyIn.const 1))
  have s := ((PolyIn.const 2).mul L).mul a
  have d := ((a.mul (a.mul orders)).add a).add (PolyIn.const 2)
  have prog := poly_list s (poly_list d (((PolyIn.const 2).mul s).add (PolyIn.const 5)))
  have tags := poly_list (a.add (PolyIn.const 1)) ((s.add n).add (PolyIn.const 4))
  exact ((n.add (PolyIn.const 1)).add ((prog.add tags).add (PolyIn.const 1))).add (PolyIn.const 1)

theorem report_time (M : CostModel) :
    ∃ (τ : Packet → ℕ) (C e : ℕ), M.Runs report τ ∧
      ∀ {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K] (t : Term V K),
        τ (prepare t) ≤ C * (scale (Fintype.card V) (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨τ,run,c,d,bound⟩ := (pts_report (M := M)).1
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) (fun i => i) := ⟨c,d,fun _ => le_rfl⟩
  obtain ⟨C,e,h⟩ := PolyIn.comp (f := fun x : Sizes => budget x.1 x.2.1 x.2.2) outer poly_budget
  refine ⟨τ,C,e,run,?_⟩
  intro V K _ _ _ _ t
  exact (bound (prepare t)).trans ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (prepare_size t)) d)).trans
    (h (Fintype.card V,Fintype.card K,t.nodes)))

end
end HasseJump.Extrema.Program
