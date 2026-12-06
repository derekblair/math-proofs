import WordMoveContains

namespace MarkedTreeCut.FivePalette
open TripodTerminal TripodClosurePure

private theorem rawRowIndex (p : Array Nat) (n : Fin 16) :
    outputRow p n.val = (perm p (fullHigh n))%16 := by
  unfold outputRow row_dest_array
  have hb : n.val < ((Array.range 16).map (fun i => (perm p (if odd i then i+16 else i))%16)).size := by
    simpa using n.isLt
  rw [getElem!_pos _ n.val hb,Array.getElem_map,Array.getElem_range]
  rfl

private theorem rawColIndex (p : Array Nat) (n : Fin 16) :
    low_dest p n.val = (perm p (fullLow n))%16 := by
  unfold low_dest low_dest_array
  have hb : n.val < ((Array.range 16).map (fun i => (perm p (if odd i then i else i+16))%16)).size := by
    simpa using n.isLt
  rw [getElem!_pos _ n.val hb,Array.getElem_map,Array.getElem_range]
  rfl

theorem literal_addr (e : Fin 5 ≃ Fin 5) (n : Fin 256) :
    (permuteCode e n).val =
      16*outputRow (layout e) (n.val/16) + low_dest (layout e) (n.val%16) := by
  rw [literal_row_col]
  have h := rawRowIndex (layout e) (highNibble n)
  have l := rawColIndex (layout e) (lowNibble n)
  change outputRow (layout e) (n.val/16) = _ at h
  change low_dest (layout e) (n.val%16) = _ at l
  rw [h,l]

theorem actualFlux_realizes (e : Fin 5 ≃ Fin 5) (p : Array Nat) (hp : p=layout e)
    (audit : wordFullAudit p = true) (f : Flux) (b : Branch (Fin 5))
    (h : RealizesBits f b) : RealizesBits ((mkMove p).flux f) (permuteBranch e b) := by
  subst p
  intro q
  let i := q.val/16
  let j := q.val%16
  have hi : i<16 := by dsimp [i]; have := q.isLt; omega
  have hj : j<16 := Nat.mod_lt _ (by decide)
  have eij : 16*i+j=q.val := Nat.div_add_mod q.val 16
  rw [←eij, contains_actualFlux _ audit _ _ _ hi hj]
  constructor
  · rintro ⟨u,hu,v,hv,hit,er,ec⟩
    let x : Fin 256 := ⟨16*u+v,by omega⟩
    have dx : x.val/16=u := by dsimp [x]; omega
    have mx : x.val%16=v := by dsimp [x]; omega
    have r : permuteCode e x=q := by
      apply Fin.ext
      rw [literal_addr,dx,mx,er,ec,eij]
    rw [←r,packed_permutes]
    exact (h x).mp hit
  · intro hq
    let x := permuteCode e.symm q
    have rx : permuteCode e x=q := by
      simpa only [x,Equiv.symm_symm] using permuteCode_inverse e.symm q
    have hh : x∈packed b := (packed_permutes e b x).mp (rx ▸ hq)
    have hu : x.val/16<16 := by have := x.isLt; omega
    have hv : x.val%16<16 := Nat.mod_lt _ (by decide)
    have eq := literal_addr e x
    rw [rx,←eij] at eq
    have hro := ps_bound (layout e) (x.val/16) hu
    have hco := low_dest_bound (layout e) (x.val%16) hv
    refine ⟨x.val/16,hu,x.val%16,hv,?_,?_,?_⟩
    · simpa only [Nat.div_add_mod] using (h x).mpr hh
    · change outputRow (layout e) (x.val/16)=i
      have hb : outputRow (layout e) (x.val/16)<16 := hro
      omega
    · change low_dest (layout e) (x.val%16)=j
      have hb : outputRow (layout e) (x.val/16)<16 := hro
      omega

theorem actualRelativeFlux (e : Fin 5 ≃ Fin 5) (f : Flux) (b : Branch (Fin 5))
    (hw : allCatalogueWords = true) (hf : RealizesBits f b) :
    ∃ k<120, perms[k]! = layout e ∧
      RealizesBits ((mkMove perms[k]!).flux f) (permuteBranch e b) := by
  obtain ⟨k,hk,he⟩ := every_relative_index e
  have hm : perms[k]! ∈ perms := he ▸ perm_witness e e.injective
  have ha := List.all_eq_true.mp hw perms[k]! (Array.mem_toList_iff.mpr hm)
  exact ⟨k,hk,he,actualFlux_realizes e _ he ha f b hf⟩

#print axioms literal_addr
#print axioms actualFlux_realizes
#print axioms actualRelativeFlux
end MarkedTreeCut.FivePalette
