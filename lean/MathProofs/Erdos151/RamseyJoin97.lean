import MathProofs.Erdos151.RamseySlope97
import MathProofs.Erdos151.RamseyPackTwenty
import MathProofs.Erdos151.RamseyBlock21E51
import MathProofs.Erdos151.RamseySeven23

/-! Separate the small exceptional family, a one-order price test and
a shared two-order price test. Nothing here assumes that the individual
Boolean tests have been evaluated. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
open Weight97

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def exceptions : Family :=
  [mask19_38_0,mask19_38_2,mask19_38_4,mask19_38_5,mask19_38_6,mask19_38_7,
   mask19_38_8,mask19_38_9,mask19_38_10,mask19_38_19,mask19_38_42,mask19_38_43,mask19_38_44]

def priced19 : Prop :=
  ∀ g ∈ family19_38, g ∉ exceptions →
    ∃ ps c b, validPrices g ps = true ∧ lower g ps c b = true ∧ c*21 + allowance 6 ps < 5*b

def priced20 : Prop :=
  ∀ g ∈ family20_45, ∃ ps c b, validPrices g ps = true ∧ lower g ps c b = true ∧
    9*c ≤ b ∧ allowance 6 ps < 23*c

theorem nineteen (extra : Blocked exceptions 6 5 21) (test : priced19) :
    Blocked family19_38 6 5 21 := by
  intro g i
  by_cases j : g ∈ exceptions
  · exact extra g j
  obtain ⟨_,_,_,valid,cost,sep⟩ := test g i j
  exact ⟨false,Weight97.empty valid cost sep⟩

theorem twenty (test : priced20) :
    Blocked family20_45 6 6 31 ∧ Blocked family20_45 6 7 40 := by
  constructor
  · intro g i
    obtain ⟨ps,c,b,valid,cost,lo,hi⟩ := test g i
    exact ⟨false,Weight97.empty valid cost (by omega)⟩
  intro g i
  obtain ⟨ps,c,b,valid,cost,lo,hi⟩ := test g i
  exact ⟨false,Weight97.empty valid cost (by omega)⟩

variable {V : Type} [Fintype V]

theorem floor27 (last : Blocked family20_45 6 6 31) : Floor V 7 27 83 := by
  refine from_cuts (n := 27) (e := 82) 10 104 [(5,51),(6,44),(6,45),(7,37)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_budget covered21_51 block27_21_51 rfl rfl
  · exact via_window (q := 20) (d := 6) (c := 44) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_budget covered20_45 last rfl rfl
  exact via_budget covered19_37 block27_19_37 rfl rfl

theorem floor28 (last : Blocked family20_45 6 7 40) : Floor V 7 28 93 := by
  refine from_cuts (n := 28) (e := 92) 13 99 [(6,51),(6,52),(7,44),(7,45)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_window (q := 21) (d := 6) (c := 51) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_window (q := 21) (d := 6) (c := 52) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_window (q := 20) (d := 7) (c := 44) rfl (by decide) (by decide) (by decide) (by decide)
  exact via_budget covered20_45 last rfl rfl

theorem inputs (extra : Blocked exceptions 6 5 21) (a : priced19) (b : priced20) :
    Inputs V := by
  obtain ⟨six,seven⟩ := twenty b
  exact ⟨ramsey_seven23,Slope97.floor25_of_19 (nineteen extra a),floor26,
    floor27 six,floor28 seven,NoSix.floor29 (V := V) no_six⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
