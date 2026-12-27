import Matrix90MassPart0
import Matrix90MassPart1
import Matrix90MassPart2
import Matrix90MassPart3
import Matrix90MassPart4
import Matrix90MassPart5
import Matrix90MassPart6
import Matrix90MassPart7
import Matrix90MassPart8
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def massFast : ℤ := (List.ofFn rowMass).sum
theorem massFast_eq : massFast = ∑ i : Fin 90,∑ j : Fin 90,q i j := by simp only [massFast,rowMass,List.sum_ofFn]
def rowMassValues : Array ℤ := #[21463,70251,70251,70251,70251,101862,537166,278222,537166,278222,278222,537166,101862,278222,278222,101862,278222,101862,537166,70251,537166,278222,537166,278222,278222,537166,537166,278222,537166,537166,440253,440253,537166,278222,440253,278222,537166,537166,70251,278222,278222,278222,440253,278222,70251,278222,278222,70251,537166,537166,537166,21463,70251,70251,70251,101862,278222,278222,101862,278222,101862,70251,278222,278222,278222,440253,278222,70251,278222,278222,70251,21463,70251,70251,101862,278222,101862,70251,278222,278222,70251,21463,70251,101862,70251,21463,537166,537166,537166,537166]
theorem rowMass_eq (i : Fin 90) : rowMass i = rowMassValues.getD i.val 0 := by
  fin_cases i
  · exact rowMass00
  · exact rowMass01
  · exact rowMass02
  · exact rowMass03
  · exact rowMass04
  · exact rowMass05
  · exact rowMass06
  · exact rowMass07
  · exact rowMass08
  · exact rowMass09
  · exact rowMass10
  · exact rowMass11
  · exact rowMass12
  · exact rowMass13
  · exact rowMass14
  · exact rowMass15
  · exact rowMass16
  · exact rowMass17
  · exact rowMass18
  · exact rowMass19
  · exact rowMass20
  · exact rowMass21
  · exact rowMass22
  · exact rowMass23
  · exact rowMass24
  · exact rowMass25
  · exact rowMass26
  · exact rowMass27
  · exact rowMass28
  · exact rowMass29
  · exact rowMass30
  · exact rowMass31
  · exact rowMass32
  · exact rowMass33
  · exact rowMass34
  · exact rowMass35
  · exact rowMass36
  · exact rowMass37
  · exact rowMass38
  · exact rowMass39
  · exact rowMass40
  · exact rowMass41
  · exact rowMass42
  · exact rowMass43
  · exact rowMass44
  · exact rowMass45
  · exact rowMass46
  · exact rowMass47
  · exact rowMass48
  · exact rowMass49
  · exact rowMass50
  · exact rowMass51
  · exact rowMass52
  · exact rowMass53
  · exact rowMass54
  · exact rowMass55
  · exact rowMass56
  · exact rowMass57
  · exact rowMass58
  · exact rowMass59
  · exact rowMass60
  · exact rowMass61
  · exact rowMass62
  · exact rowMass63
  · exact rowMass64
  · exact rowMass65
  · exact rowMass66
  · exact rowMass67
  · exact rowMass68
  · exact rowMass69
  · exact rowMass70
  · exact rowMass71
  · exact rowMass72
  · exact rowMass73
  · exact rowMass74
  · exact rowMass75
  · exact rowMass76
  · exact rowMass77
  · exact rowMass78
  · exact rowMass79
  · exact rowMass80
  · exact rowMass81
  · exact rowMass82
  · exact rowMass83
  · exact rowMass84
  · exact rowMass85
  · exact rowMass86
  · exact rowMass87
  · exact rowMass88
  · exact rowMass89
theorem massFast_val : massFast=23822200 := by
  have he : rowMass = (fun i : Fin 90 => rowMassValues.getD i.val 0) := funext rowMass_eq
  unfold massFast
  rw [he]
  decide
theorem total_mass : (∑ i : Fin 90,∑ j : Fin 90,Q i j)=23822200 := by
  calc
    _ = ((∑ i : Fin 90,∑ j : Fin 90,q i j : ℤ):ℝ) := by push_cast; rfl
    _ = _ := by rw [←massFast_eq,massFast_val]; norm_num
theorem zero_mass_int : fibreFast z=900000 := by decide
theorem zero_diff : ∀ v : Fin 5,diff z v=0 := by decide
#print axioms massFast_eq
#print axioms rowMass_eq
#print axioms massFast_val
#print axioms total_mass
#print axioms zero_mass_int
#print axioms zero_diff
end Stencil90
