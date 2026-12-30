import MathProofs.HasseJump.ExpressionExteriorReports
import MathProofs.HasseJump.TraversalCost

/-! # Charging numerical iteration on the actual states

The machine runs on all inputs. Only on the designated family do we
bound the charge of every visited state by a common allowance. The
machine need not evaluate that allowance or recognize the family.
-/

namespace HasseJump.Clique.Search.Probe
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (fold_ticks)

theorem iterate_fast {B : Type} [Code B] {M : CostModel} {d : Bool} {A : Poset → Prop}
    {f : Poset → B → B} {seed : Poset → B} {ticks : Poset → ℕ}
    {bill : Poset × B → ℕ} {bound : Poset → ℕ}
    (loop : Within M bill (fun q : Poset × B => f q.1 q.2))
    (init : PTS M seed) (clock : PTS M ticks) (cost : Parts.ByPalette d A bound)
    (limit : ∀ p, A p → ∀ j ≤ ticks p, bill (p,(f p)^[j] (seed p)) ≤ bound p) :
    Exterior.Fast M d A (fun p => (f p)^[ticks p] (seed p)) := by
  obtain ⟨⟨t,run,pt⟩,out⟩ := loop
  obtain ⟨C,e,price⟩ := pt.add out
  obtain ⟨a,left⟩ := M.fst (α := Poset) (β := B × ℕ)
  obtain ⟨b,right⟩ := M.snd (α := Poset) (β := B × ℕ)
  obtain ⟨c,state⟩ := M.fst (α := B) (β := ℕ)
  let fee := a + (b+c)
  have tick : M.Runs (fun q : Poset × B × ℕ => f q.1 q.2.1)
      (fun q => fee + t (q.1,q.2.1)) :=
    M.comp (M.pair left (M.comp right state)) run
  obtain ⟨setup,start,ps⟩ := (PTS.ident.pair (init.pair (PTS.range' clock))).1
  let xs := fun p => List.range (ticks p)
  let history := fun p => foldAccs (fun s (_ : ℕ) => f p s) (seed p) (xs p)
  let time := fun p => setup p + (((history p).map fun q => fee + t (p,q.1)).sum +
    (xs p).length + 1)
  have exec : M.Runs (fun p => (f p)^[ticks p] (seed p)) time := by
    have run := M.comp start (M.foldl tick)
    refine M.of_eq run ?_
    intro p
    change _ = (List.range (ticks p)).foldl (fun s _ => f p s) (seed p)
    rw [fold_ticks,List.length_range]
  let scale := fun p : Poset => csize p + bound p
  let cap := fun p => fee + C * (bound p + 1)^e
  have input : PolyIn (fun p : Poset => csize p) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have extra : PolyIn bound scale := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have len : PolyIn ticks csize := clock.2.mono fun _ => by simp
  have count := PolyIn.comp (f := id) len input
  have power : PolyIn (fun z : ℕ => C * (z+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  have unitCost : PolyIn cap scale :=
    (PolyIn.const fee).add (PolyIn.comp (f := bound) power extra)
  have before := PolyIn.comp (f := id) ps input
  have initial := PolyIn.comp (f := id) init.2 input
  have total := (before.add (((count.mul unitCost).add count).add (PolyIn.const 1))).add
    (initial.add unitCost)
  have base := ((Parts.vertices_bound d A).poly polyIn_csize_posets).add cost
  obtain ⟨g,u,upper⟩ := base.poly total
  refine ⟨time,exec,g,u,fun p hp => ?_⟩
  have each (j : ℕ) (hj : j ≤ ticks p) :
      fee + (t (p,(f p)^[j] (seed p)) + csize (f p ((f p)^[j] (seed p)))) ≤ cap p :=
    Nat.add_le_add_left ((price (p,(f p)^[j] (seed p))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (limit p hp j hj)) _))) _
  have size : csize ((f p)^[ticks p] (seed p)) ≤ csize (seed p) + cap p := by
    cases h : ticks p with
    | zero => exact Nat.le_add_right _ _
    | succ j =>
      rw [Function.iterate_succ_apply']
      have last := each j (show j ≤ ticks p by rw [h]; exact Nat.le_succ _)
      exact ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans last)).trans
        (Nat.le_add_left _ _)
  have paid : ∀ q ∈ history p, fee + t (p,q.1) ≤ cap p := by
    intro q hq
    obtain ⟨j,hj,eq,_⟩ := mem_foldAccs hq
    change j < (List.range (ticks p)).length at hj
    rw [List.length_range] at hj
    rw [eq,fold_ticks,List.length_take,show (xs p).length = ticks p from List.length_range,
      min_eq_left hj.le]
    exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (each j hj.le)
  have sum := sum_map_le_of_mem (v := fun q : B × ℕ => fee + t (p,q.1)) paid
  have length : (history p).length = (xs p).length := foldAccs_length _ _ _
  rw [length,show (xs p).length = ticks p from List.length_range] at sum
  refine Nat.le_trans (Nat.add_le_add ?_ size) (upper p hp)
  change time p ≤ setup p + (ticks p * cap p + ticks p + 1)
  unfold time
  rw [show (xs p).length = ticks p from List.length_range]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right sum _) _) _

end HasseJump.Clique.Search.Probe
