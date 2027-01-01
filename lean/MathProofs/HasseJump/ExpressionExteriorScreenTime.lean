import MathProofs.HasseJump.ExpressionExteriorEstimate
import MathProofs.HasseJump.ExpressionExteriorEquivalence

/-! # Charging the polynomial screen and characterizing bounded discovery -/

namespace HasseJump.Clique.Search.Exterior.Screen
open HasseTreedepth Param
open Cuts.Numeric (Masks update pts_update pts_listed pts_least)
open Frontier.Transfer.Traversal (fold_ticks)
open Profiles (width)

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset}
  {B : A → ℕ} {D : A → Masks}

theorem size (d : Bool) (p : Poset) (xs : Masks) (b j : ℕ) :
    csize (rounds d p xs b j) ≤ csize xs + 1 := by
  cases j with
  | zero => simp [rounds]
  | succ j =>
    rw [rounds,Function.iterate_succ_apply',update]
    exact (Cuts.Numeric.filtered _ _).trans (Nat.le_succ _)

theorem pts_test (d : Bool) (p : PTS M P) (xs : PTS M D) (b : PTS M B) :
    PTS M fun a => test d (P a) (D a) (B a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have op : PTS M fun q : A × Masks × ℕ =>
      update d (P q.1) (P q.1).code.N (B q.1) (D q.1) q.2.1 :=
    pts_update d (pts_up p) (pts_up n) (pts_up b) (pts_up xs) PTS.snd.fst'
  have ticks := PTS.range' (n.add (PTS.const 1))
  have machine : PTS M fun a => rounds d (P a) (D a) (B a) ((P a).code.N+1) := by
    refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks (xs.2.add (PolyIn.const 1)) ?_).of_eq
      fun a => ?_
    · intro a i _
      change csize (((List.range ((P a).code.N+1)).take i).foldl
        (fun z _ => update d (P a) (P a).code.N (B a) (D a) z) []) ≤ _
      rw [fold_ticks]
      exact size d (P a) (D a) (B a) _
    · change rounds d (P a) (D a) (B a) ((P a).code.N+1) =
        (List.range ((P a).code.N+1)).foldl
          (fun z _ => update d (P a) (P a).code.N (B a) (D a) z) []
      rw [fold_ticks,List.length_range,rounds]
  exact pts_listed machine (PTS.range' n)

theorem pts_estimate (d : Bool) : PTS M (estimate d) := by
  have n : PTS M fun q : Input => q.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have ok : PTS M (viable d) := pts_test d PTS.fst PTS.snd n
  have least := pts_least (F := fun q : Input => test d q.1 q.2) n
    (pts_test d PTS.fst.fst' PTS.fst.snd' PTS.snd)
  exact PTS.cond' ok least (PTS.const 0)

theorem criterion (M : CostModel) (d : Bool) (F : Poset → Prop) :
    (∃ g, Tapes M d F g) ↔
      ∃ (g : ℕ → ℕ) (D : Poset → Masks), Fast M d F D ∧
        ∀ p, F p → 0 < estimate d (request D p) ∧
          estimate d (request D p) ≤ g (width d p) := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨D,gen,ok⟩ := h.orders.guides
    refine ⟨fun k => g k + g k,D,gen,fun p hp => ?_⟩
    have hit := ok p hp
    have pair := bounds (q := request D p) hit
    have le := winner_le (q := request D p) hit
    exact ⟨(Parts.width_pos p d).trans_le pair.2.2.lower,pair.2.1.trans (Nat.add_le_add le le)⟩
  · rintro ⟨g,D,gen,ok⟩
    refine ⟨g,Guides.tapes ⟨D,gen,fun p hp => ?_⟩⟩
    exact (positive (ok p hp).1).mono (ok p hp).2

theorem order_criterion (M : CostModel) (d : Bool) (F : Poset → Prop) :
    (∃ g, Tapes M d F g) ↔
      ∃ (g : ℕ → ℕ) (xs : Poset → List ℕ), Fast M d F xs ∧
        ∀ p, F p → (xs p).Perm (List.range p.code.N) ∧
          0 < estimate d (ordered p (xs p)) ∧
          estimate d (ordered p (xs p)) ≤ g (width d p) := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨xs,gen,ok⟩ := h.orders
    refine ⟨fun k => g k + g k,xs,gen,fun p hp => ?_⟩
    obtain ⟨perm,hit⟩ := ok p hp
    have pair := bounds (q := ordered p (xs p)) hit
    have le := winner_le (q := ordered p (xs p)) hit
    exact ⟨perm,(Parts.width_pos p d).trans_le pair.2.2.lower,
      pair.2.1.trans (Nat.add_le_add le le)⟩
  · rintro ⟨g,xs,gen,ok⟩
    apply (criterion M d F).mpr
    exact ⟨g,fun p => intervals p.code.N (xs p),gen.intervals,fun p hp => (ok p hp).2⟩

end HasseJump.Clique.Search.Exterior.Screen
