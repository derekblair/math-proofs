import WB00
import WB01
import WB02
import WB03
import WB04
import WB05
import WB06
import WB07
import WB08
import WB09
import WB10
import WB11
import WB12
import WB13
import WB14
import WB15
import WB16
import WB17
import WB18
import WB19
import WB20
import WB21
import WB22
import WB23
import WB24
import WB25
import WB26
import WB27
import WB28
import WB29
import WB30
import WB31
import WB32
import WB33
import WB34
import HubSmallRosterModular
import SurvivorTable
namespace RefinedCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
def allW : List Witness := wb00++wb01++wb02++wb03++wb04++wb05++wb06++wb07++wb08++wb09++wb10++wb11++wb12++wb13++wb14++wb15++wb16++wb17++wb18++wb19++wb20++wb21++wb22++wb23++wb24++wb25++wb26++wb27++wb28++wb29++wb30++wb31++wb32++wb33++wb34
def allQ : List (ℕ×ℕ×ℕ×ℕ) := qb00++qb01++qb02++qb03++qb04++qb05++qb06++qb07++qb08++qb09++qb10++qb11++qb12++qb13++qb14++qb15++qb16++qb17++qb18++qb19++qb20++qb21++qb22++qb23++qb24++qb25++qb26++qb27++qb28++qb29++qb30++qb31++qb32++qb33++qb34
theorem allWValid : allW.all checkW=true := by
  simp only [allW,List.all_append,wb00Valid,wb01Valid,wb02Valid,wb03Valid,wb04Valid,wb05Valid,wb06Valid,wb07Valid,wb08Valid,wb09Valid,wb10Valid,wb11Valid,wb12Valid,wb13Valid,wb14Valid,wb15Valid,wb16Valid,wb17Valid,wb18Valid,wb19Valid,wb20Valid,wb21Valid,wb22Valid,wb23Valid,wb24Valid,wb25Valid,wb26Valid,wb27Valid,wb28Valid,wb29Valid,wb30Valid,wb31Valid,wb32Valid,wb33Valid,wb34Valid,Bool.and_true]
def expected (R S : List (ℕ×ℕ×ℕ×ℕ)) : List (ℕ×ℕ×ℕ×ℕ) :=
  (R.filter fun q=> !(S.contains q)).flatMap fun q =>
    let (d,p,m0,rho):=q
    (List.range' 1 m0).map fun m => (d,p,m,rho)
theorem allWQuad : allW.map quad=allQ := by
  simp only [allW,allQ,List.map_append,wb00Quad,wb01Quad,wb02Quad,wb03Quad,wb04Quad,wb05Quad,wb06Quad,wb07Quad,wb08Quad,wb09Quad,wb10Quad,wb11Quad,wb12Quad,wb13Quad,wb14Quad,wb15Quad,wb16Quad,wb17Quad,wb18Quad,wb19Quad,wb20Quad,wb21Quad,wb22Quad,wb23Quad,wb24Quad,wb25Quad,wb26Quad,wb27Quad,wb28Quad,wb29Quad,wb30Quad,wb31Quad,wb32Quad,wb33Quad,wb34Quad]
theorem expectedEq : allQ = expected HubEndpointCheck.frozen ResidueTable.finalResidue := by decide +kernel
theorem witnessRoster : allW.map quad = expected HubEndpointCheck.frozen ResidueTable.finalResidue := allWQuad.trans expectedEq
theorem witness_of_table (T : List Witness) (R S : List (ℕ×ℕ×ℕ×ℕ))
    (hvalid : T.all checkW=true) (hroster : T.map quad=expected R S)
    {d p m0 rho m : ℕ} (hR : (d,p,m0,rho)∈R) (hS : (d,p,m0,rho)∉S)
    (hm : 1≤m) (hm0 : m≤m0) :
    ∃ w : Witness,w.d=d ∧ w.p=p ∧ w.m=m ∧ w.rho=rho ∧ checkW w=true := by
  have hh : (d,p,m,rho)∈expected R S := by
    unfold expected
    apply List.mem_flatMap.mpr
    refine ⟨(d,p,m0,rho),?_,?_⟩
    · simp [hR,hS]
    · apply List.mem_map.mpr
      exact ⟨m,List.mem_range'_1.mpr (by omega),rfl⟩
  rw [←hroster] at hh
  obtain ⟨w,hw,heq⟩ := List.mem_map.mp hh
  simp only [quad,Prod.mk.injEq] at heq
  exact ⟨w,heq.1,heq.2.1,heq.2.2.1,heq.2.2.2,List.all_eq_true.mp hvalid w hw⟩
theorem witness_exists {d p m0 rho m : ℕ}
    (hR : (d,p,m0,rho)∈HubEndpointCheck.frozen) (hS : (d,p,m0,rho)∉ResidueTable.finalResidue)
    (hm : 1≤m) (hm0 : m≤m0) :
    ∃ w : Witness,w.d=d ∧ w.p=p ∧ w.m=m ∧ w.rho=rho ∧ checkW w=true :=
  witness_of_table allW HubEndpointCheck.frozen ResidueTable.finalResidue allWValid witnessRoster hR hS hm hm0
#print axioms allWValid
#print axioms witnessRoster
#print axioms witness_exists
end RefinedCheck
