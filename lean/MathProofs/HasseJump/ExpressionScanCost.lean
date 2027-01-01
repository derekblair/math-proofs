import MathProofs.HasseJump.ExpressionKey
import MathProofs.HasseJump.SeekCost

/-! # Charging a scan with an input-dependent allowance

The key count depends on both the vertex count and the current palette.
While the scan advances, only the palette varies. A successful bound
therefore controls every step on this input, including the ticks after
the first success.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param
open Frontier.Transfer.Traversal (seek nextGuess seek_fold)

theorem capacity_mono {n i k : ℕ} (h : i ≤ k) : capacity n i ≤ capacity n k :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul h h))

variable {α : Type} [Code α] {M : CostModel}

/-- An allowance may depend on the input without being computed by the
machine. The only monotonicity required is along each input's guesses. -/
theorem seek_cost {ok : α → ℕ → Bool} {n stop : α → ℕ} {budget : α → ℕ → ℕ}
    (hn : PTS M n) (success : ∀ x, ok x (stop x) = true) (mono : ∀ x, Monotone (budget x))
    (step : ∃ t, M.Runs (fun q : α × ℕ × ℕ => nextGuess (ok q.1) q.2.1) t ∧
      PolyIn t (fun q => budget q.1 q.2.1 + csize q)) :
    ∃ time, M.Runs (fun x => seek (ok x) (n x) 0) time ∧
      PolyIn time (fun x => budget x (stop x) + stop x + csize x) := by
  obtain ⟨t,run,C,e,bound⟩ := step
  obtain ⟨setup,init,ps⟩ :=
    (PTS.ident.pair ((PTS.const 0).pair (PTS.range' hn))).1
  let s := fun x => budget x (stop x) + stop x + csize x
  let b := fun x => s x + n x + 4
  let cost := fun x => C * (b x + 1)^e
  have self : PolyIn s s := PolyIn.self
  have input : PolyIn (fun x : α => csize x) s := self.mono fun _ => Nat.le_add_left _ _
  have pn : PolyIn n csize := hn.2.mono fun _ => by simp
  have len : PolyIn n s := PolyIn.comp (f := fun x : α => x) pn input
  have pb : PolyIn b s := (self.add len).add (PolyIn.const 4)
  have power : PolyIn (fun z : ℕ => C * (z+1)^e) id := ⟨C,e,fun _ => le_rfl⟩
  have pc : PolyIn cost s := PolyIn.comp (f := b) power pb
  have pre := PolyIn.comp (f := fun x : α => x) ps input
  refine ⟨_,?_,pre.add (((len.mul pc).add len).add (PolyIn.const 1))⟩
  refine M.mono (M.of_eq (M.comp init (M.foldl run)) (g := fun x => seek (ok x) (n x) 0)
    (fun x => by simpa only [List.length_range] using seek_fold (ok x) (List.range (n x)) 0))
    (fun x => ?_)
  let f := fun (i _ : ℕ) => nextGuess (ok x) i
  let l := List.range (n x)
  have fixed : ∀ a ∈ l, ∀ i, i ≤ stop x → f i a ≤ stop x := by
    intro a _ i hi
    unfold f nextGuess
    split
    · exact hi
    · rename_i h
      have ne : i ≠ stop x := fun eq => h (eq.symm ▸ success x)
      omega
  have each : ∀ p ∈ foldAccs f 0 l, t (x,p.1,p.2) ≤ cost x := by
    intro p hp
    have hi := foldAccs_induct (f := f) (P := fun i => i ≤ stop x) (Nat.zero_le _) fixed p hp
    have hj : p.2 < n x := List.mem_range.mp (mem_foldAccs hp).choose_spec.2.2
    have small := mono x hi
    refine (bound (x,p.1,p.2)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [b,s,csize_prod,csize_nat]
    omega
  have total := sum_map_le_of_mem (v := fun p : ℕ × ℕ => t (x,p.1,p.2)) each
  rw [foldAccs_length] at total
  change setup x + (((foldAccs f 0 l).map (fun p => t (x,p.1,p.2))).sum + l.length + 1) ≤
    setup x + (n x * cost x + n x + 1)
  rw [show l.length = n x from List.length_range] at total ⊢
  omega

end HasseJump.Clique.Search.Coded
