import MathProofs.HasseJump.ExpressionExteriorCost
import MathProofs.HasseJump.ExpressionPower

/-! # Fixed-parameter cost of the guided decision and shortest tape

The numerical rows use the old generator with both dimensions set
to the palette size. The input includes the entire list of supports.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax Frontier.Transfer
open Cuts.Numeric (Masks)

def volume (k : ℕ) := capacity k k

theorem volume_mono : Monotone volume := by
  intro i k le
  exact (Coded.capacity_mono (n := i) le).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) le))

def spaceBound (n k m : ℕ) := listBudget (m * volume k) (tapeBudget n k)

theorem run_size (d : Bool) (p : Poset) (D : Masks) (k j : ℕ) :
    csize (run d p D k j) ≤ spaceBound p.code.N k D.length := by
  rw [run_eq]
  apply listBudget_bound
  · rw [List.length_map]
    exact bound d p D k j
  intro w m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  apply named_size
  rw [named,encode_length]
  exact (entry ht).1

variable {A : Type} [Code A] {M : CostModel} {K : A → ℕ} {P : A → Poset} {D : A → Masks}

theorem pts_run (d : Bool) (p : PTS M P) (xs : PTS M D) (k : PTS M K)
    (cap : PolyIn (fun x => volume (K x)) csize) :
    PTS M fun x => run d (P x) (D x) (K x) (horizon (P x).code.N) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have pn : PolyIn (fun x => (P x).code.N) csize := n.2.mono fun _ => by simp
  have pk : PolyIn K csize := k.2.mono fun _ => by simp
  have m : PolyIn (fun x => (D x).length) csize := xs.2.mono fun _ => length_le_csize _
  have rs : PTS M fun x => slots (D x) (K x) := PTS.product' xs (Coded.pts_rows k k cap)
  have op : PTS M fun q : A × List Tape × ℕ =>
      advance d (P q.1) (K q.1) (slots (D q.1) (K q.1)) q.2.1 :=
    ((pts_up p).pair ((pts_up k).pair ((pts_up rs).pair PTS.snd.fst'))).comp (pts_advance d)
  have len := ((pn.mul pn).add ((PolyIn.const 3).mul pn)).add (PolyIn.const 1)
  have width := (((PolyIn.const 2).mul pk).add pn).add (PolyIn.const 9)
  have tape := ((len.mul width).add len).add (PolyIn.const 1)
  have rows := m.mul cap
  have size : PolyIn (fun x => spaceBound (P x).code.N (K x) (D x).length) csize :=
    ((rows.mul tape).add rows).add (PolyIn.const 1)
  have ticks := PTS.range' (Coded.pts_horizon n)
  refine (pts_foldl_gen op PTS.ident (PTS.const []) ticks size ?_).of_eq fun x => ?_
  · intro x i _
    change csize (((List.range (horizon (P x).code.N)).take i).foldl
      (fun b _ => advance d (P x) (K x) (slots (D x) (K x)) b) []) ≤ _
    rw [Traversal.fold_ticks]
    exact run_size d (P x) (D x) (K x) _
  · change run d (P x) (D x) (K x) (horizon (P x).code.N) =
      (List.range (horizon (P x).code.N)).foldl
        (fun b _ => advance d (P x) (K x) (slots (D x) (K x)) b) []
    rw [Traversal.fold_ticks,List.length_range,run]

theorem pts_trial (d : Bool) (p : PTS M P) (xs : PTS M D) (k : PTS M K)
    (cap : PolyIn (fun x => volume (K x)) csize) :
    PTS M fun x => trial d (P x) (D x) (K x) :=
  (PTS.filter₂ (P := fun x => Coded.finish d (P x).code) (pts_run d p xs k cap)
    (Coded.pts_finish d (pts_up (p.comp pts_posetCode)) PTS.snd)).comp Coded.pts_pick

theorem trial_time (d : Bool) (p : PTS M P) (xs : PTS M D) (k : PTS M K) :
    Within M (fun x => volume (K x) + csize x) (fun x => trial d (P x) (D x) (K x)) := by
  have v : PTS M fun q : Coded.Pad K K => q.val := PTS.ident.recode fun _ => rfl
  exact Coded.unpad k k (pts_trial d (v.fst'.comp p) (v.fst'.comp xs) (v.fst'.comp k)
    (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)))

end HasseJump.Clique.Search.Exterior
