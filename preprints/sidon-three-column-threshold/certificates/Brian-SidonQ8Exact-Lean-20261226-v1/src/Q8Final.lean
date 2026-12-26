import Q8Block00
import Q8Block01
import Q8Block02
import Q8Block03
import Q8Block04
import Q8Block05
import Q8Block06
import Q8Block07
import Q8Block08
import Q8Block09
import Q8Block10
import Q8Block11
import Q8Block12
import Q8Block13
import Q8Block14
import Q8Block15
import Q8Block16
import Q8Block17
import Q8Block18
import Q8Block19
import Q8Block20
import Q8Block21
import Q8Block22
import Q8Block23
import Q8Block24
import Q8Block25
import Q8Block26
import Q8Block27
import Q8Block28
import Q8Block29
import Q8Block30
import Q8Block31
import Q8Witness
namespace SidonClique
theorem q8AllChecks (s : ℕ) (hs : s < 512) :
    ∃ c : Cert, check (q8Adj s) (q8Candidates s) 23 c = true := by
  have h : s/16 < 32 := by omega
  interval_cases h' : s/16
  · exact q8Block00 s (by omega) (by omega)
  · exact q8Block01 s (by omega) (by omega)
  · exact q8Block02 s (by omega) (by omega)
  · exact q8Block03 s (by omega) (by omega)
  · exact q8Block04 s (by omega) (by omega)
  · exact q8Block05 s (by omega) (by omega)
  · exact q8Block06 s (by omega) (by omega)
  · exact q8Block07 s (by omega) (by omega)
  · exact q8Block08 s (by omega) (by omega)
  · exact q8Block09 s (by omega) (by omega)
  · exact q8Block10 s (by omega) (by omega)
  · exact q8Block11 s (by omega) (by omega)
  · exact q8Block12 s (by omega) (by omega)
  · exact q8Block13 s (by omega) (by omega)
  · exact q8Block14 s (by omega) (by omega)
  · exact q8Block15 s (by omega) (by omega)
  · exact q8Block16 s (by omega) (by omega)
  · exact q8Block17 s (by omega) (by omega)
  · exact q8Block18 s (by omega) (by omega)
  · exact q8Block19 s (by omega) (by omega)
  · exact q8Block20 s (by omega) (by omega)
  · exact q8Block21 s (by omega) (by omega)
  · exact q8Block22 s (by omega) (by omega)
  · exact q8Block23 s (by omega) (by omega)
  · exact q8Block24 s (by omega) (by omega)
  · exact q8Block25 s (by omega) (by omega)
  · exact q8Block26 s (by omega) (by omega)
  · exact q8Block27 s (by omega) (by omega)
  · exact q8Block28 s (by omega) (by omega)
  · exact q8Block29 s (by omega) (by omega)
  · exact q8Block30 s (by omega) (by omega)
  · exact q8Block31 s (by omega) (by omega)
theorem exact_q8_24 : (∃ A : Finset ℕ, A.card=24 ∧ (∀ a∈A,a≤79) ∧ PhiFreeNat 8 A) ∧
    (∀ A : Finset ℕ, (∀ a∈A,a≤78) → PhiFreeNat 8 A → A.card<24) :=
  ⟨⟨q8Witness,q8Witness_card,q8Witness_bound,q8Witness_free⟩, no24_general q8AllChecks⟩
end SidonClique
#print axioms SidonClique.q8AllChecks
#print axioms SidonClique.exact_q8_24
