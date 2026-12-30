import MathProofs.HasseJump.ExpressionCoreRankList
import MathProofs.HasseJump.ExpressionScanCost
import MathProofs.HasseJump.PowerTime

/-! # Paying for the last successful capacity, including earlier scans -/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (seek nextGuess)
open Cuts.Numeric (Masks)

variable {A : Type} [Code A] {M : CostModel}
  {n : A → ℕ} {price : A → ℕ → ℕ} {ok : A → ℕ → Bool}
  {fuel : A → ℕ}

theorem scan_time (ticks : PTS M n)
    (testCost : Within M (fun q : A × ℕ => price q.1 q.2 + csize q) (fun q => ok q.1 q.2))
    (mono : ∀ a, Monotone (price a))
    (hit : ∀ a, ok a (seek (ok a) (n a) 0) = true)
    (within : ∀ a, seek (ok a) (n a) 0 ≤ n a)
    (cap : PolyIn (fun a => price a (seek (ok a) (n a) 0)) fuel)
    (input : ∀ a, csize a ≤ fuel a) :
    Within M fuel (fun a => seek (ok a) (n a) 0) := by
  let s := fun q : A × ℕ × ℕ => price q.1 q.2.1 + csize q
  have pair : Within M s (fun q : A × ℕ × ℕ => (q.1,q.2.1)) :=
    Within.of_pts (PTS.fst.pair PTS.snd.fst') (fun _ => Nat.le_add_left _ _)
  have fee : PolyIn (fun q : A × ℕ × ℕ => price q.1 q.2.1) s :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have yes := pair.comp testCost (fee.add pair.2)
  have act : PTS M fun z : ℕ × Bool => if z.2 then z.1 else z.1+1 :=
    (PTS.cond' PTS.snd PTS.fst (PTS.fst.add (PTS.const 1))).of_eq fun z => by
      cases z.2 <;> rfl
  have step : Within M s (fun q : A × ℕ × ℕ => nextGuess (ok q.1) q.2.1) :=
    ((pair.post PTS.snd).pair yes).post act
  obtain ⟨t,run,cost⟩ := Coded.seek_cost ticks hit mono step.1
  have len := Within.of_pts ticks input
  have small : PolyIn (fun a => seek (ok a) (n a) 0) fuel :=
    len.2.mono fun a => (within a).trans (by simp)
  have raw : PolyIn (fun a : A => csize a) fuel := PolyIn.self.mono input
  refine ⟨⟨t,run,PolyIn.comp (f := id) cost ((cap.add small).add raw)⟩,?_⟩
  exact len.2.mono fun a => by rw [csize_nat,csize_nat]; exact Nat.succ_le_succ (within a)

abbrev Request := Poset × ℕ

theorem bank_time :
    Within M (fun q : Request × ℕ => 2^q.2 + csize q)
      (fun q => bank q.1.1 q.1.2 (2^q.2)) := by
  let f := fun q : Request × ℕ => 2^q.2 + csize q
  have pair : Within M f (fun q => (q.2,q.1)) :=
    Within.of_pts (PTS.snd.pair PTS.fst) (fun _ => Nat.le_add_left _ _)
  have power : PolyIn (fun q : Request × ℕ => 2^q.2) f :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have pad := pair.comp (power_within 2) (pair.2.add power)
  have once : PTS M fun q : Request × ℕ => bank q.1.1 q.1.2 q.2 :=
    pts_enumerate PTS.fst.fst' PTS.fst.snd' PTS.snd (PTS.const ([],[]))
  exact ((pair.post PTS.snd).pair pad).post once

noncomputable def fee (q : Request) := mass q.1 q.2 + csize q

theorem exponent_time : Within M fee (fun q => exponent q.1 q.2) := by
  have testCost : Within M (fun q : Request × ℕ => 2^q.2 + csize q)
      (fun q => fits q.1.1 q.1.2 q.2) :=
    bank_time.post (PTS.lt' (PTS.const 0) (PTS.length' PTS.ident))
  have cost : PolyIn (fun q : Request => 2^exponent q.1 q.2) fee :=
    ((PolyIn.const 2).mul PolyIn.self).mono fun q => (exponent_spec q.1 q.2).2.2.trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact scan_time (price := fun _ i => 2^i) (ok := fun q : Request => fits q.1 q.2)
    ((PTS.fst.comp pts_posetCode).comp pts_N) testCost
    (fun _ _ _ le => Nat.pow_le_pow_right (by decide) le)
    (fun q => (fits_iff _ _ _).mpr (exponent_spec q.1 q.2).2.1)
    (fun q => (exponent_spec q.1 q.2).1) cost (fun _ => Nat.le_add_left _ _)

theorem directory_time : Within M fee (fun q => directory q.1 q.2) := by
  have args := (Within.of_pts (PTS.ident (M := M)) (s := fee)
    (fun _ => Nat.le_add_left _ _)).pair exponent_time
  have power : PolyIn (fun q : Request => 2^exponent q.1 q.2) fee :=
    ((PolyIn.const 2).mul PolyIn.self).mono fun q => (exponent_spec q.1 q.2).2.2.trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact args.comp bank_time (power.add args.2)

end HasseJump.Clique.Search.Cores.Traces
