import MathProofs.Erdos151.RamseyHigh96

/-! Among roots of minimum adjusted score, use one of maximum degree
after excluding the eight tested branches. A tie with a tested branch
must be handled by that branch first. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open ActiveCuts.RowMasks.CutSearch Window94

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def leastAt (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∀ w ∈ S, score G S v + 10*(neighborsIn G S w).card ≤
    score G S w + 10*(neighborsIn G S v).card

def Priority (G : SimpleGraph V) (S : Finset V) (d c : ℕ) : Prop :=
  Minimum G S 10 [(d,c)] ∧
    ∀ w ∈ S, leastAt G S w → 5 ≤ (neighborsIn G S w).card ∧ (neighborsIn G S w).card ≤ d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem every_minimum (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136)
    (outside : ¬ Minimum G S 10 through76) {w : V} (j : w ∈ S) (best : leastAt G S w) :
    ∃ c, ((neighborsIn G S w).card,c) ∈ above76 ∧ mass G (dual G S w) = 2*c := by
  have low : score G S w < 10*(neighborsIn G S w).card + 82 := by
    by_contra! high
    have line : S.card*82 ≤ (S.card-10)*mass G S := by
      apply h.line_bound
      intro v i
      have := best v i
      change _ ≤ score G S v
      omega
    rw [n,m] at line
    omega
  obtain ⟨c,e⟩ := mass_even G (dual G S w)
  have r := h.away j
  have lim := (edge_bounds 6 (by decide) r).1
  have lb : 2*raised (dual G S w).card ≤ mass G (dual G S w) := by
    unfold raised
    split
    next i => exact tight_six_floors.1 r i
    split
    next i => exact tight_six_floors.2.1 r i
    split
    next i => exact tight_six_floors.2.2 r i
    exact (edge_bounds 6 (by decide) r).2
  have ub := r.outside (empty_subset _)
  simp only [card_empty,zero_mul,add_zero,sum_empty] at ub
  have := h.mass_split j
  have := dual_size (G := G) j
  have order : 25-((neighborsIn G S w).card+1) = (dual G S w).card := by omega
  have table : checkCuts 6 25 68 10 82 raised Window95.outer = true := by decide +kernel
  have cut := checkCuts_mem table (h.deg j) (c := c) (by omega)
  rw [order] at cut
  unfold score at low
  have k := cut lim (by omega) (by omega) (by omega)
  have ne : ((neighborsIn G S w).card,c) ≠ (7,24) := by
    intro eq
    rw [Prod.mk.injEq] at eq
    have := Window95.floor17 r (by omega)
    omega
  have reduced : ((neighborsIn G S w).card,c) ∈ Window95.outer12 :=
    (List.mem_erase_of_ne ne).2 k
  exact ⟨c,(split76 _ reduced).resolve_left (fun i => outside ⟨w,j,c,i,e,best⟩),e⟩

theorem priority (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136)
    (outside : ¬ Minimum G S 10 through76) :
    High G S ∧ ∃ p ∈ above76, Priority G S p.1 p.2 := by
  have high := (alternative h n m).resolve_left outside
  obtain ⟨v,i,_,_,_,best⟩ := high.choice
  let T := S.filter (leastAt G S)
  obtain ⟨u,k,top⟩ := exists_max_image T (fun x => (neighborsIn G S x).card)
    (show T.Nonempty from ⟨v,mem_filter.mpr ⟨i,best⟩⟩)
  obtain ⟨j,b⟩ := mem_filter.mp k
  obtain ⟨c,branch,e⟩ := every_minimum h n m outside j b
  refine ⟨high,⟨_,c⟩,branch,⟨u,j,c,List.mem_singleton.mpr rfl,e,b⟩,?_⟩
  intro w l least
  obtain ⟨a,atw,_⟩ := every_minimum h n m outside l least
  have lower : ∀ p ∈ above76, 5 ≤ p.1 := by decide
  exact ⟨lower _ atw,top w (mem_filter.mpr ⟨l,least⟩)⟩

end Erdos151.Window96
