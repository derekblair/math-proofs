import MathProofs.HasseJump.ExpressionProbeOptions

/-! # Updating the table without rebuilding the exchange graph -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)

variable {p : Poset} {f : Check} {W U : Finset (Fin p.code.N)}
  {b : Bank} {B : Finset (Fin p.code.N × Bool)} {s : Tickets} {j : ℕ}

private theorem first_left {α : Type} {xs : List α} (h : xs.length ≠ 0) (ys : List α) (d : α) :
    (xs ++ ys).getD 0 d ∈ xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x l => exact List.mem_cons_self

theorem choose_spec (ok : Checks f) (h : Lists b B) (valid : Matching (target false p) W U B)
    (tab : LayerTable p W U B j s) (stop : Blocked (target false p) (layer (target false p) W U B j) B)
    {x : Fin p.code.N} (reach : x ∈ layer (target false p) W U B (j+1)) :
    ∃ C, Lists ((options f p b s x.val).getD 0 []) C ∧
      Moved (target false p) W U B (layer (target false p) W U B (j+1)) x C := by
  by_cases seen : x ∈ layer (target false p) W U B j
  · have m : (options f p b s x.val).getD 0 [] ∈ old s x.val :=
      first_left ((old_iff tab x).mpr seen) (swaps f p b s x.val) []
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp m
    obtain ⟨mem,test⟩ := List.mem_filter.mp ha
    obtain ⟨t,_,e,C,hC,move⟩ := tab.origin _ mem
    have key : t.1 = x := Fin.ext ((congrArg Prod.fst e).trans (of_decide_eq_true test))
    refine ⟨C,eq ▸ hC,?_⟩
    rw [← key]
    exact move.weaken layer_mono
  have empty : old s x.val = [] := List.length_eq_zero_iff.mp
    (not_not.mp (mt (old_iff tab x).mp seen))
  have ne := (options_iff ok h tab (layer_sub reach)).mpr reach
  have m := first_mem ne []
  change (old s x.val ++ swaps f p b s x.val).getD 0 [] ∈ old s x.val ++ swaps f p b s x.val at m
  have keymem : (options f p b s x.val).getD 0 [] ∈ swaps f p b s x.val :=
    (List.mem_append.mp m).resolve_left (by rw [empty]; simp)
  obtain ⟨⟨a,u⟩,ha,eq⟩ := List.mem_map.mp keymem
  obtain ⟨mem,test⟩ := List.mem_filter.mp ha
  obtain ⟨ma,mu⟩ := List.mem_product.mp mem
  obtain ⟨t,ht,e,C,hC,move⟩ := tab.origin _ ma
  obtain ⟨q,hq,rfl⟩ := h.origin _ mu
  change (decide (q.1.val = x.val) && !f (p,drop b (name q),a.1)) = true at test
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    ← e,ok p (h.remove q) t] at test
  have fresh : t ∉ C.erase q := fun mem => move.vacancy t (mem_erase.mp mem).2 rfl
  refine ⟨_,?_,advance_path (p := t) (q := q) valid move stop ht hq (Fin.ext test.1)
    test.2 seen reach⟩
  change a.1 :: drop a.2 (name q) = _ at eq
  rw [← eq,← e]
  exact (hC.remove q).push fresh

theorem grow_spec {T : Finset (Fin p.code.N)} (sub : W ⊆ T) (ok : Checks f)
    (h : Lists b B) (valid : Matching (target false p) W (allowed T W) B)
    (tab : LayerTable p W (allowed T W) B j s)
    (stop : Blocked (target false p) (layer (target false p) W (allowed T W) B j) B) :
    LayerTable p W (allowed T W) B (j+1) (grow f (input p T W) b s) := by
  have avail := free_list p T W sub
  dsimp only [grow,input]
  constructor
  · intro t ht
    have reach := (mem_product.mp ht).1
    have m := layer_sub reach
    refine ⟨_,List.mem_map.mpr ⟨name t,List.mem_filter.mpr
      ⟨avail.has t (mem_product.mpr ⟨m,mem_univ _⟩),?_⟩,rfl⟩⟩
    rw [Bool.not_eq_true',decide_eq_false_iff_not]
    exact (options_iff ok h tab m).mpr reach
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨m,test⟩ := List.mem_filter.mp hu
    obtain ⟨t,ht,rfl⟩ := avail.origin _ m
    rw [Bool.not_eq_true',decide_eq_false_iff_not] at test
    have reach := (options_iff ok h tab (mem_product.mp ht).1).mp test
    obtain ⟨C,bank,move⟩ := choose_spec ok h valid tab stop reach
    exact ⟨t,mem_product.mpr ⟨reach,mem_univ _⟩,rfl,C,bank.trim,move⟩

end HasseJump.Clique.Search.Probe.Table
