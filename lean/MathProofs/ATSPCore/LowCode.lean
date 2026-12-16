import MathProofs.ATSPCore.LowFormula
import MathProofs.ATSPCore.OrderPorts

/-! An explicit instruction list for all off-diagonal low tests. The
empty factor list accepts every off-diagonal pair. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

open Form
variable {V : Type}

def every (f : I → Form O) : List I → Form O
  | [] => neg low
  | i::l => both (f i) (every f l)

theorem every_val (x : O → Bool) (f : I → Form O) (l : List I) :
    (every f l).val x = true ↔ ∀ i ∈ l, (f i).val x = true := by
  induction l <;> simp [every,neg,both,val, *]

theorem every_size (f : I → Form O) (h : ∀ i, (f i).size ≤ k) (l : List I) :
    (every f l).size ≤ 1+l.length*(k+1) := by
  induction l with
  | nil => simp [every,neg,size]
  | cons i l ih =>
    have := h i
    simp only [every,both,size,List.length_cons,Nat.succ_mul]
    omega

variable [Fintype I] [DecidableEq V]

def mandatory (p : Order I) (b : ℕ) (u v : V) :=
  both (gate (fun _ _ => decide (u ≠ v)) low low) (every (check b u v) p.items)

theorem mandatory_ok (p : Order I) (a : Instance V I b) (S : Finset V) (u v : V) :
    ((mandatory p b u v).val (load (a,S)) = true ↔ a.N.low a.w u v) ∧
      (mandatory p b u v).size ≤ testCost (Fintype.card I) b := by
  have r (i : I) := check_ok a S u v i
  constructor
  · simp only [mandatory,both,val,Bool.and_eq_true,decide_eq_true_eq,every_val,
      fun i => (r i).1,Network.low,p.full,forall_true_left]
  have t := every_size _ (fun i => (r i).2) p.items
  rw [p.count] at t
  simp only [mandatory,both,size,testCost]
  nlinarith

variable [Fintype V]

def lowNet (v : Order V) (p : Order I) (b : ℕ) :=
  assemble (fun i : V × V => mandatory p b i.1 i.2) (v.pairs v).items

theorem low_correct (v : Order V) (p : Order I) (a : Instance V I b) (S : Finset V) (u w : V) :
    (lowNet v p b).run (load (a,S)) (u,w) = true ↔ a.N.low a.w u w := by
  rw [lowNet,run _ _ (v.pairs v).full]
  exact (mandatory_ok p a S u w).1

theorem low_length (v : Order V) (p : Order I) (b : ℕ) :
    (lowNet v p b).ops.length ≤ Fintype.card V*Fintype.card V*testCost (Fintype.card I) b := by
  let a : Instance V I b :=
    ⟨⟨fun _ _ => False,fun _ _ => 0,fun _ _ => False,fun _ _ => False,fun _ _ => 0,fun _ _ => 0⟩,
      fun _ _ => 0,fun _ _ => safe_zero b,fun _ _ => safe_zero b,fun _ _ => safe_zero b⟩
  have t := count (f := fun i : V × V => mandatory p b i.1 i.2)
    (v.pairs v).items (fun i => (mandatory_ok p a ∅ i.1 i.2).2)
  rw [Order.count,Fintype.card_prod] at t
  exact t

end ATSPCore.Emit
