import MathProofs.Erdos151.RamseyCompleteRows

/-! Recover the two exact families already covered by the catalogue.
Read the degree sum from the same numbering that is used for the row test. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

def degreeSum (g : List ℕ) :=
  ∑ i ∈ range g.length, ((range g.length).filter fun j => (g.getD i 0).testBit j = true).card

def selectFamily (q c : ℕ) :=
  catalogue.filter fun g => decide (g.length = q) && decide (degreeSum g = 2*c)

def family20_44 : Family :=
  [core00,core01,core02,core03,core04,core05,core06,core07,core08,core09,
   core10,core11,core12,core13,core14]

def family21_51 : Family := [core15,core16,core17,core18]

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem select20 : selectFamily 20 44 = family20_44 := by decide +kernel
theorem select21 : selectFamily 21 51 = family21_51 := by decide +kernel

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {Q : Finset V} {g : List ℕ} {f : ℕ → V}

theorem read_layout (r : Layout G Q g f) : g.length = Q.card ∧ degreeSum g = mass G Q := by
  have inj : Set.InjOn f ↑(range g.length) :=
    fun i a j b => r.inj i (mem_range.mp a) j (mem_range.mp b)
  have full : (range g.length).image f = Q := by
    refine Subset.antisymm (image_subset_iff.mpr (fun i u => r.point i (mem_range.mp u))) ?_
    intro x u
    obtain ⟨i,a,e⟩ := r.onto x u
    exact mem_image.mpr ⟨i,mem_range.mpr a,e⟩
  constructor
  · rw [← full,card_image_of_injOn inj,card_range]
  have each (i) (u : i ∈ range g.length) :
      ((range g.length).filter fun j => (g.getD i 0).testBit j = true).card =
        (neighborsIn G Q (f i)).card := by
    rw [neighborsIn,← full,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
    exact congrArg card (filter_congr (fun j v => r.edge i (mem_range.mp u) j (mem_range.mp v)))
  rw [degreeSum,sum_congr rfl each]
  exact (sum_image (s := range g.length) (f := fun x => (neighborsIn G Q x).card)
    inj).symm.trans (by rw [full]; rfl)

theorem selected [Fintype V] {q c : ℕ} (w : SixWindow q c) :
    Known V 6 q c (selectFamily q c) := by
  intro A T h n m
  obtain ⟨a,i,F,r⟩ := catalogue_covers h (n.symm ▸ w) m
  obtain ⟨l,e⟩ := read_layout r
  refine ⟨a,List.mem_filter.mpr ⟨i,?_⟩,F,r⟩
  simp [l,n,e,m]

theorem covered20_44 [Fintype V] : Known V 6 20 44 family20_44 := by
  rw [← select20]
  exact selected (by simp [SixWindow])

theorem covered21_51 [Fintype V] : Known V 6 21 51 family21_51 := by
  rw [← select21]
  exact selected (by simp [SixWindow])

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
