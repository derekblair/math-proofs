import RowsAll
import HubIntegrated
import HubSmallRosterModular
import WitnessAllModular
import RefinedActual
import SurvivorTable
open GraphClassRows HubEndpointCheck
namespace HubIntegrated
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem finiteHubNo {n d p m ρ : ℕ}
    (hd : 4≤d) (hd' : d≤999) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ=sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hne : (d,p,m,ρ)≠(4,3,2,1))
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=d+p+ρ+m-2) (hn : d+p+ρ+m-2+2=n+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+ρ)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  have hr : ρ<sFor d p := by omega
  by_cases H : 39≤d
  · have hrow := rows_sound H hd' allRows
    have hpair := row_sound hp hp' hrow
    have hg := pair_sound (show 1≤d by omega) hp hp' hpar hρ hr hcond hpair
    rw [←hS] at hg
    exact good_no hg A isD hl hs he hn hD hL hDeg hNeed
  · by_cases hg : good d p (sFor d p) ρ=true
    · rw [←hS] at hg
      exact good_no hg A isD hl hs he hn hD hL hDeg hNeed
    · have hb : good d p (sFor d p) ρ=false := Bool.eq_false_of_not_eq_true hg
      have hmem := mem_smallRoster hd (show d≤38 by omega) hp hp' hρ hr hpar hcond hb
      rw [roster_eq] at hmem
      have hme : sFor d p-ρ=m := by omega
      rw [hme] at hmem
      by_cases hfinal : (d,p,m,ρ)∈ResidueTable.finalResidue
      · obtain ⟨I,hI⟩ := ResidueTable.survivorWitness hfinal hne
        exact ResidueFast.actual_no I hI A isD (by omega) hl hs hconn he hn hmpos hD hL (by omega) hDeg hNeed
      · obtain ⟨w,wd,wp,wm,wr,wok⟩ := RefinedCheck.witness_exists hmem hfinal hmpos (le_refl m)
        unfold RefinedCheck.checkW at wok
        rw [wd,wp,wm,wr] at wok
        have he' : (edgeSet A).card+2=d+p+ρ+m := by rw [he]; omega
        exact RefinedCheck.refined_no wok A isD hl hs he' hD hL hDeg hNeed
#print axioms finiteHubNo
end HubIntegrated
