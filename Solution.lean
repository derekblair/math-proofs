module
public import GP2CoreB
@[expose] public section
namespace GP2Registry
open ParityKS StrictGuard2 GP2 StrictPopulation GP2Pop
/-- A finite signed-grid to strict two-dimensional FF permutation-count identity.
The observation has unnormalized score 3. All balanced indexed labelings of
one distinct-axis cloud are represented once. The external planar counting-CSP
and grid drawing preprocessing are NOT asserted by this theorem. -/
theorem grid_exact_ff_population (P:Nat→Nat→Bool) (X Y:Nat)
    (hb:outerZero P X Y) (A:Grid) (hs:signedCell P A) (hc:capOne (prefGrid A)):
    ∃ (n:Nat) (obs:List Event) (pop:List (List Event)),
      n=2*(points P X Y).length+24*probeN X Y+10 ∧
      obs∈pop ∧ groupScore obs=3 ∧
      pop.length=pascalChoose n (n/2) ∧
      (pop.filter fun l=>decide (3≤groupScore l)).length+
        (goodMasks P X Y).length*8^(probeN X Y)*2*2^(nFill P X Y)=pop.length ∧
      (∀ l∈pop, (bits l).length=n∧(bits l).count true=n/2∧
        l.map xy=obs.map xy∧distinct l ∧ (∀ e∈l,e.w=1∨e.w= -1)) ∧
      (∀ l∈pop,∀ t∈pop,bits l=bits t→l=t) ∧
      pop.Nodup ∧
      (∀ b∈fixedLabels n (n/2),∃ l∈pop,bits l=b) := by
  obtain ⟨obs,hobs,hscore⟩:=GP2Pop.observed P X Y hb A hs hc
  obtain ⟨hlen,hpop,hinj,hsurj⟩:=GP2Pop.population_properties P X Y hb obs
  let Q:=GP2Pop.pop P X Y
  let cloud:=GP2Pop.cfgCloud P X Y
  let L:=Q.map cloud
  have hcl : ∀ q∈Q,∀ r∈Q,cloud q=cloud r→q=r := by
    intro q hq r hr hqr
    apply hinj q hq r hr
    rw [←(hpop q hq).2.2.1,←(hpop r hr).2.2.1]
    exact congrArg bits hqr
  refine ⟨GP2Pop.nObs P X Y,cloud obs,L,GP2Pop.nObs_exact P X Y hb,?_,hscore,?_,?_,?_,?_,?_,?_⟩
  · exact List.mem_map.mpr ⟨obs,hobs,rfl⟩
  · simpa [L,Q] using hlen
  · have ht:=GP2Pop.tail_exact P X Y hb
    have hfilter:(L.filter fun l=>decide (3≤groupScore l)).length=(GP2Pop.tail P X Y).length:=by
      unfold L Q cloud GP2Pop.pop GP2Pop.tail
      rw [List.filter_map,List.length_map]
      rfl
    rw [hfilter,ht]
    simpa [L,Q] using hlen.symm
  · intro l hl
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hl
    obtain ⟨h1,h2,h3,h4,h5⟩:=hpop q hq
    exact ⟨by rw [h3];exact h1,by rw [h3];exact h2,h4,h5,GP2Pop.cfgCloud_signs P X Y hb q⟩
  · intro l hl t ht he
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hl
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ht
    have hqr: q=r:=by
      apply hinj q hq r hr
      rw [←(hpop q hq).2.2.1,←(hpop r hr).2.2.1]
      exact he
    rw [hqr]
  · unfold L
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hn:Q.Nodup:=(StrictPopulation.cfg_nodup _ _ _).filter _
    exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem (fun {q r} hq hr hne he=>hne (hcl q hq r hr he))
  · intro b hb'
    obtain ⟨q,hq,hq'⟩:=hsurj b hb'
    exact ⟨cloud q,List.mem_map.mpr ⟨q,hq,rfl⟩,(hpop q hq).2.2.1.trans hq'⟩
#print axioms grid_exact_ff_population
end GP2Registry
end
