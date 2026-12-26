import SurvGroup0
import SurvGroup1
import SurvGroup2
import SurvGroup3
import SurvGroup4
import SurvGroup5
namespace ResidueTable
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def finalResidue : List Quad := [(4,2,1,2),(4,3,2,1),(4,3,1,2),(5,2,1,2),(5,4,2,1),(5,4,1,2),(6,2,2,2),(6,2,1,3),(6,3,2,2),(6,3,1,3),(6,4,2,2),(6,4,1,3),(6,5,3,1),(6,5,2,2),(6,5,1,3),(7,2,2,3),(7,2,1,4),(7,4,3,2),(7,4,2,3),(7,4,1,4),(8,2,3,3),(8,2,2,4),(8,2,1,5),(8,4,3,3),(8,4,2,4),(8,4,1,5),(8,5,4,2),(8,5,3,3),(8,5,2,4),(8,5,1,5),(8,7,2,3),(8,7,1,4),(9,4,3,3),(10,2,4,3),(10,3,4,3),(10,4,4,3),(10,5,4,3),(11,2,4,4),(11,6,5,3),(11,6,4,4),(12,2,5,4),(12,3,5,4),(12,6,6,3),(12,6,5,4),(12,6,4,5),(12,7,6,3),(12,7,5,4),(12,7,4,5),(14,7,6,4),(15,4,7,5),(15,4,6,6),(15,8,7,4),(15,8,6,5),(16,4,8,5),(16,4,7,6),(19,10,9,5)]
def survivorTable : List CertRecord := surv0++surv1++surv2++surv3++surv4++surv5
theorem survivorPass : survivorTable.all valid=true := by
  simp only [survivorTable,List.all_append,surv0Pass,surv1Pass,surv2Pass,surv3Pass,surv4Pass,surv5Pass,Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem survivorRoster : survivorTable.map Prod.fst = finalResidue.filter (fun q=>q != (4,3,2,1)) := by decide +kernel
theorem survivorWitness {d p m rho : ℕ} (h : (d,p,m,rho)∈finalResidue)
    (hne : (d,p,m,rho)≠(4,3,2,1)) :
    ∃ I,ResidueFast.check d p m rho I=true := by
  have hh : (d,p,m,rho)∈finalResidue.filter (fun q=>q != (4,3,2,1)):=by
    simp [h,hne]
  rw [←survivorRoster] at hh
  obtain ⟨⟨q,I⟩,hm,heq⟩ := List.mem_map.mp hh
  change q=(d,p,m,rho) at heq
  subst q
  exact ⟨I,List.all_eq_true.mp survivorPass _ hm⟩
#print axioms survivorPass
#print axioms survivorRoster
#print axioms survivorWitness
end ResidueTable
