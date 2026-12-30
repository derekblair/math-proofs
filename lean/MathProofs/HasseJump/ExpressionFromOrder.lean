import MathProofs.HasseJump.ExpressionSynthesisTime
import MathProofs.HasseJump.ExpressionQueries
import MathProofs.HasseJump.ExpressionTime

/-! # Paying for synthesis and the ensuing jump queries

The search already visits every future matrix. Its contribution to the
budget absorbs the extra labels of orientation and the two private-leaf
colours in a slot query. The colouring factor still depends exponentially
on the number of vertices.
-/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax

private theorem small_power (m : ℕ) :
    (m+1)^m ≤ 2^((m+1)*m) := by
  rw [pow_mul]
  have h : m+1 < 2^(m+1) := Nat.lt_two_pow_self
  exact Nat.pow_le_pow_left h.le _

theorem allowance_bound (k extra : ℕ) (le : extra ≤ 2) :
    Compiler.allowance (4*k+extra) ≤
      (2^(k*k+1))^600 + (2^(k*k+1))^600 := by
  rw [Compiler.allowance,← pow_mul]
  let m := 4*k+extra
  have big : (4*m+1)*(4*m) ≤ (k*k+1)*600 := by
    have h : m ≤ 4*k+2 := Nat.add_le_add_left le _
    have sq : k ≤ k*k+1 := by
      cases k with
      | zero => decide
      | succ k => nlinarith
    exact (Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 4 h))
      (Nat.mul_le_mul_left 4 h)).trans (by nlinarith)
  have small : (2*m+1)*(2*m) + 2*m ≤ (k*k+1)*600 := by
    exact le_trans (by nlinarith) big
  apply Nat.add_le_add
  · refine (Nat.mul_le_mul_right (2^(2*m)) (small_power (2*m))).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) small
  · exact (small_power (4*m)).trans (Nat.pow_le_pow_right (by decide) big)

def orderBudget (p : Poset) := effort p (coverWidth p)

theorem allowance_poly (extra : ℕ) (le : extra ≤ 2) :
    PolyIn (fun p => Compiler.allowance (4*coverWidth p+extra)) orderBudget := by
  let b := fun p => 2^(coverWidth p * coverWidth p)
  have self : PolyIn orderBudget orderBudget := PolyIn.self
  have h : PolyIn b orderBudget := self.mono fun p =>
    (Nat.le_mul_of_pos_left _ (show 0 < (coverWidth p+1)^p.code.N from
      Nat.pow_pos (Nat.succ_pos _))).trans (Nat.le_add_right _ _)
  have two : PolyIn (fun p => 2^(coverWidth p * coverWidth p+1)) orderBudget :=
    (h.mul (PolyIn.const 2)).mono fun p => (pow_succ 2 _).le
  have poly : PolyIn (fun z : ℕ => z^600) id := PolyBounded.id.pow 600
  have high := PolyIn.comp (f := fun p => 2^(coverWidth p * coverWidth p+1)) poly two
  exact (high.add high).mono fun p => allowance_bound (coverWidth p) extra le

variable {M : CostModel} {A B : Type} [Code A] [Code B]

private theorem plain {f : Orientation.Data → B} (extra : ℕ) (le : extra ≤ 2)
    (h : Within M (fun q : Orientation.Data =>
      csize q + Compiler.allowance (4*q.2.1+extra)) f) :
    Within M orderBudget (fun p => f (prepare p)) :=
  (prepare_time M).comp h ((prepare_time M).2.add (allowance_poly extra le))

theorem automatic_report (M : CostModel) :
    Within M orderBudget (fun p => Orientation.report (prepare p)) :=
  plain 0 (by decide) Orientation.report_time

theorem automatic_first (M : CostModel) :
    Within M orderBudget (fun p => Orientation.firstList (prepare p)) :=
  plain 2 le_rfl Orientation.first_time

def Automatic (M : CostModel) (f : Orientation.Data × A → B) :=
  Within M (fun q : Poset × A => orderBudget q.1 + csize q.2)
    (fun q => f (prepare q.1,q.2))

private theorem liftPacket (cost : Poset → ℕ) (g : Poset → Orientation.Data)
    (nc : ∀ p, p.code.N ≤ cost p)
    (prep : Within M cost g)
    (power : PolyIn (fun p => Compiler.allowance (4*(g p).2.1+2)) cost)
    {f : Orientation.Data × A → B}
    (h : Within M (fun q : Orientation.Data × A =>
      csize q + Compiler.allowance (4*q.1.2.1+2)) f) :
    Within M (fun q : Poset × A => cost q.1 + csize q.2)
      (fun q => f (g q.1,q.2)) := by
  let s := fun q : Poset × A => cost q.1 + csize q.2
  have self : PolyIn s s := PolyIn.self
  have left : PolyIn (fun q : Poset × A => cost q.1) s :=
    self.mono fun _ => Nat.le_add_right _ _
  have right : PolyIn (fun q : Poset × A => csize q.2) s :=
    self.mono fun _ => Nat.le_add_left _ _
  have n : PolyIn (fun q : Poset × A => q.1.code.N) s :=
    left.mono fun q => nc q.1
  have size : PolyIn (fun q : Poset × A => csize q) s :=
    ((PolyIn.comp (f := Prod.fst) polyIn_csize_posets n).add right).add (PolyIn.const 1)
  obtain ⟨u,idRun,pu⟩ := (PTS.ident (M := M) (α := Poset × A)).1
  have input : Within M s (fun q : Poset × A => q) :=
    ⟨⟨u,idRun,PolyIn.comp (f := id) pu size⟩,size⟩
  have data := (input.post PTS.fst).comp prep left
  have packet := data.pair (input.post PTS.snd)
  exact packet.comp h (packet.2.add (PolyIn.comp (f := Prod.fst) power left))

theorem automatic {f : Orientation.Data × A → B}
    (h : Within M (fun q : Orientation.Data × A =>
      csize q + Compiler.allowance (4*q.1.2.1+2)) f) : Automatic M f := by
  have power : PolyIn (fun p => Compiler.allowance (4*(prepare p).2.1+2)) orderBudget := by
    have key : (fun p => (prepare p).2.1) = coverWidth := by
      funext p
      obtain ⟨t,_,e,_⟩ := prepare_spec p
      rw [e]
      rfl
    exact (allowance_poly 2 le_rfl).mono fun p =>
      (congrArg (fun n => Compiler.allowance (4*n+2)) (congrFun key p)).le
  exact liftPacket orderBudget prepare (fun _ => Nat.le_add_left _ _) (prepare_time M) power h

theorem automatic_indexing (M : CostModel) :
    Automatic M Orientation.conditioned ∧ Automatic M Orientation.indexWalk ∧
      Automatic M Orientation.vertices :=
  ⟨automatic Orientation.conditioned_time,automatic Orientation.index_time,
    automatic Orientation.vertices_time⟩

end HasseJump.Clique.Search
