import MathProofs.HasseJump.ExpressionCoreGridExactParts

/-! # Adding small supports and bounded rounds of unions to a guide

Every round retains the earlier list, even when the input contains
duplicates or noncanonical masks. The polynomial bound is for each
fixed number of rounds.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Cuts.Numeric (Masks code code_length)
open Probe.Numeric (merge_eq singleton_code)
open Exterior (Listed)

def expand (n : ℕ) (D : Masks) : ℕ → Masks
  | 0 => D ++ ([] :: (List.range n).map fun i => [i])
  | r+1 =>
    let rows := expand n D r
    rows ++ (rows ×ˢ rows).map fun z => Probe.Numeric.merge n z.1 z.2

theorem pts_expand (r : ℕ) {M : CostModel} :
    PTS M fun z : ℕ × Masks => expand z.1 z.2 r := by
  induction r with
  | zero =>
    exact PTS.append' PTS.snd (PTS.cons' (PTS.const [])
      (PTS.map₂ (F := fun _ (i : ℕ) => [i]) (PTS.range' PTS.fst)
        (PTS.cons' PTS.snd (PTS.const []))))
  | succ r ih =>
    exact PTS.append' ih (PTS.map₂ (F := fun z (st : List ℕ × List ℕ) =>
      Probe.Numeric.merge z.1 st.1 st.2) (PTS.product' ih ih)
        (Frontier.pts_listing (PTS.range' PTS.fst.fst') (PTS.append' PTS.snd.fst' PTS.snd.snd')))

variable {n : ℕ} {D : Masks} {S T : Finset (Fin n)}

theorem expand_mem (r : ℕ) (m : Listed D S) : Listed (expand n D r) S := by
  induction r with
  | zero => exact List.mem_append_left _ m
  | succ r ih => exact List.mem_append_left _ ih

theorem expand_small (r : ℕ) (le : S.card ≤ 1) : Listed (expand n D r) S := by
  induction r with
  | zero =>
    rw [Listed,expand]
    apply List.mem_append_right
    rcases eq_empty_or_nonempty S with h | h
    · have eq : code S = [] := List.length_eq_zero_iff.mp (by rw [code_length,h,card_empty])
      rw [eq]
      exact List.mem_cons_self
    obtain ⟨x,rfl⟩ := card_eq_one.mp (le.antisymm (card_pos.mpr h))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨x.val,List.mem_range.mpr x.isLt,(singleton_code x).symm⟩)
  | succ r ih => exact List.mem_append_left _ ih

theorem expand_union {r : ℕ} (a : Listed (expand n D r) S) (b : Listed (expand n D r) T) :
    Listed (expand n D (r+1)) (S ∪ T) := by
  rw [Listed,expand]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨(code S,code T),List.mem_product.mpr ⟨a,b⟩,merge_eq S T⟩)

end HasseJump.Clique.Search.Cores.Traces.Grid
