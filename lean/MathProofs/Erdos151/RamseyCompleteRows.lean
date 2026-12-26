import MathProofs.Erdos151.RamseyTightRows
import MathProofs.Erdos151.RamseyCutTo44From15
import MathProofs.Erdos151.RamseyCutTo51From15
import MathProofs.Erdos151.RamseyCutTo52From14
import MathProofs.Erdos151.RamseyCutTo52From15
import MathProofs.Erdos151.RamseyCutTo52From16

/-! Close the focused route. Even at the special cut the numberings
cover every completion, without using uniqueness of the degree-six
vertex. This route to order 63 is separate from RamseyActive63. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

/-- Cutting at either endpoint removes exactly the isolated edge. -/
theorem IsolatedPair.cut (pair : IsolatedPair G S) (h : Thin G S 5) (m : mass G S = 44) :
    ∃ x ∈ S, (neighborsIn G S x).card = 1 ∧ mass G (dual G S x) = 42 := by
  obtain ⟨B,sub,size,reg,cost⟩ := pair
  have low (x) (i : x ∈ B) : 1 ≤ (neighborsIn G S x).card :=
    (reg x i).symm.le.trans (card_le_card (filter_subset_filter _ sub))
  have one (x) (i : x ∈ B) : (neighborsIn G S x).card = 1 := by
    by_contra ne
    have strict := sum_lt_sum low ⟨x,i,lt_of_le_of_ne (low x i) (fun eq => ne eq.symm)⟩
    rw [sum_const,smul_eq_mul,size] at strict
    omega
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < B.card by omega)
  have eq : neighborsIn G B x = neighborsIn G S x :=
    eq_of_subset_of_card_le (filter_subset_filter _ sub) ((one x i).trans (reg x i).symm).le
  have r := h.mass_split (sub i)
  rw [rowsum,← eq,sum_congr rfl (fun y j => one y (mem_neighbors.mp j).1),
    sum_const,smul_eq_mul,reg x i] at r
  exact ⟨x,sub i,one x i,by omega⟩

namespace ActiveCuts.RowMasks
open CutSearch
variable [Fintype V]

theorem isolated_coverage (h : Thin G S 6) (n : S.card = 21) (m : mass G S = 104)
    {v : V} (i : v ∈ S) (q : (dual G S v).card = 14)
    (c : mass G (dual G S v) = 44) (pair : IsolatedPair G (dual G S v)) :
    ∃ g ∈ catalogue, ∃ f, Layout G S g f := by
  obtain ⟨x,j,d,e⟩ := pair.cut (h.away i) c
  obtain ⟨g,u,f,r⟩ := branch14_22_12_21 (h.away i) q c x j d e
  obtain ⟨cert,ok⟩ := checked21_52_14_22 g u
  have := dual_size (G := G) i
  exact coversCuts_sound h i r ok n (by omega) (by omega)

theorem five_cases : FiveCases V := by
  intro A T e h window m v i b _ c entry
  have := dual_size (G := A) i
  rcases entry with ord|⟨last,q,edges,_,pair⟩
  · simp only [focusedRest,remainingCuts,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ord
    rcases ord with a|a|a|a
    · exact branch20_44_15_26 h a.1 (by omega) v i (by omega) (by omega)
    · exact branch21_51_15_26 h a.1 (by omega) v i (by omega) (by omega)
    · exact branch21_52_15_26 h a.1 (by omega) v i (by omega) (by omega)
    exact branch21_52_16_32 h a.1 (by omega) v i (by omega) (by omega)
  have n : T.card = 21 := by unfold SixWindow at window; omega
  exact isolated_coverage h n (by omega) i q (by omega) pair

theorem focused_coverage : FocusedCoverage V := FiveCases.focused (V := V) five_cases
theorem root_coverage : RootCoverage V := FocusedCoverage.root (V := V) focused_coverage
theorem catalogue_covers : Covers V catalogue := RootCoverage.covers (V := V) root_coverage
theorem window_tests : WindowTests V := catalogue_windows catalogue_covers
theorem no_six : NoSix V := WindowTests.noSix (V := V) window_tests

end ActiveCuts.RowMasks

open ActiveCuts.RowMasks
variable [Fintype V]

theorem ramsey_eight29 (S : Finset V) : RamseyOn S 29 8 :=
  ActiveCuts.ramsey_of_floor (ActiveCuts.NoSix.floor29 (V := V) no_six) (by decide) S

theorem ramsey_nine36 (S : Finset V) : RamseyOn S 36 9 :=
  ActiveCuts.nine_of_81 (ActiveCuts.NoSix.floor27 (V := V) no_six) S

theorem bound_from_catalogue63 (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_rows G hk n h no_six

end Erdos151
