import MathProofs.HasseJump.AnchorPrimes
import MathProofs.HasseJump.AnchorTransport
import MathProofs.HasseJump.PowerTime

/-! # Emitting the entire list of prime-tagged queries

Input in unary: number of calls, prime threshold, number of anchors,
shift and item list. The list of primes is made once. The size and
time charge includes all matrices and all supplied deletion lists.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param Clique.Slots.Syntax

abbrev Batch := ℕ × ℕ × ℕ × ℕ × List Item
abbrev Calls := List (ℕ × Modulator.Target)

namespace Batch

noncomputable def line (x : Batch) (p : ℕ) :=
  (p,build (x.2.2.1,p,x.2.2.2))

noncomputable def emit (x : Batch) (ps : List ℕ) : Calls :=
  (List.range x.1).map fun i => line x (ps.getD i 0)

noncomputable def calls (x : Batch) := emit x (scan x.2.1 (2^x.1 * x.2.1))

theorem length_calls (x : Batch) : (calls x).length = x.1 := by
  simp only [calls,emit,List.length_map,List.length_range]

theorem get_calls (x : Batch) (i : Fin x.1) :
    (calls x).get ⟨i.val,by rw [length_calls]; exact i.isLt⟩ =
      line x (selected x.1 x.2.1 i) := by
  simp only [calls,emit,List.get_eq_getElem,List.getElem_map,List.getElem_range,selected]

variable {M : CostModel}

theorem pts_line : PTS M fun q : Batch × ℕ => line q.1 q.2 := by
  have p : PTS M fun q : Batch × ℕ => q.2 := PTS.snd
  have rest : PTS M fun q : Batch × ℕ => q.1.2.2 := PTS.fst.snd'.snd'
  exact p.pair ((rest.fst'.pair (p.pair rest.snd')).comp pts_build)

theorem pts_emit : PTS M fun q : Batch × List ℕ => emit q.1 q.2 := by
  have lookup : PTS M fun q : (Batch × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
    PTS.getD' PTS.fst.snd' PTS.snd 0
  exact PTS.map₂ (F := fun (q : Batch × List ℕ) i => line q.1 (q.2.getD i 0))
    (PTS.range' PTS.fst.fst') ((PTS.fst.fst'.pair lookup).comp pts_line)

def budget (x : Batch) := csize x + 2^x.1

theorem calls_time : Within M budget calls := by
  have input : Within M budget (fun x : Batch => x) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_right _ _)
  have pow : Within M budget (fun x : Batch => 2^x.1) := power_within 2
  have d : PTS M fun q : Batch × ℕ => q.1.2.1 := PTS.fst.snd'.fst'
  have interval := (input.pair pow).post (d.pair (PTS.snd.mul d))
  exact (input.pair (interval.post pts_scan)).post pts_emit

def problem : Parameterized where
  I := Batch
  size := csize
  param := Prod.fst

theorem calls_fpt : FPTComputable M problem calls := by
  obtain ⟨t,run,c,e,h⟩ := (calls_time (M := M)).1
  refine ⟨t,run,fun k => c * (2^k + 1)^e,e,fun x => ?_⟩
  change _ ≤ c * (2^x.1 + 1)^e * (csize x + 1)^e
  rw [mul_assoc,← mul_pow]
  have bound (a b : ℕ) : a + b + 1 ≤ (b + 1) * (a + 1) := by
    rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_one]
    omega
  exact (h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound _ _) e))

end Batch
end HasseJump.AnchorOrder
