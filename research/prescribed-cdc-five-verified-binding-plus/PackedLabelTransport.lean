import ActualPackedFork
import LabelTransport

open scoped BigOperators

namespace MarkedTreeCut.FivePalette
open TripodTerminal TripodClosurePure

def extendCode (p : Fin 256) : {f : Fin 5 → Color // (∑ i,f i)=sA} :=
  (prescribedFluxEquiv 4 sA).symm (decodeCode p)

theorem extend_projection (p : Fin 256) : projection (extendCode p).val=decodeCode p :=
  (prescribedFluxEquiv 4 sA).apply_symm_apply _

theorem extend_encodes (f : Fin 5 → Color) (hf : (∑ i,f i)=sA) :
    (extendCode (encodeCode (projection f))).val=f := by
  apply projection_inj_on_stem (extendCode _).property hf
  rw [extend_projection,code_left]

theorem packed_iff_extended_flow (b : Branch (Fin 5)) (p : Fin 256) :
    p∈packed b ↔ Flow b sA (extendCode p).val := by
  change (∃ f, Flow b sA f ∧ projection f=decodeCode p) ↔ _
  constructor
  · rintro ⟨f,h,proj⟩
    have e : f=(extendCode p).val :=
      projection_inj_on_stem (flux_sum_eq_stem h) (extendCode p).property
        (proj.trans (extend_projection p).symm)
    rwa [e] at h
  · intro h
    exact ⟨_,h,extend_projection p⟩

theorem permute_sum (e : Fin 5 ≃ Fin 5) (f : Fin 5 → Color) :
    (∑ i, permuteFlux e f i)=∑ i,f i := by
  simpa only [permuteFlux] using Equiv.sum_comp e.symm f

def permuteCode (e : Fin 5 ≃ Fin 5) (p : Fin 256) : Fin 256 :=
  encodeCode (projection (permuteFlux e (extendCode p).val))

theorem extend_permuteCode (e : Fin 5 ≃ Fin 5) (p : Fin 256) :
    (extendCode (permuteCode e p)).val=permuteFlux e (extendCode p).val := by
  unfold permuteCode
  apply extend_encodes
  rw [permute_sum]
  exact (extendCode p).property

theorem permuteCode_inverse (e : Fin 5 ≃ Fin 5) (p : Fin 256) :
    permuteCode e.symm (permuteCode e p)=p := by
  unfold permuteCode
  rw [←show permuteCode e p=
    encodeCode (projection (permuteFlux e (extendCode p).val)) from rfl,
    extend_permuteCode,permuteFlux_inverse,extend_projection,code_right]

theorem packed_permutes (e : Fin 5 ≃ Fin 5) (b : Branch (Fin 5)) (p : Fin 256) :
    permuteCode e p ∈ packed (permuteBranch e b) ↔ p∈packed b := by
  rw [packed_iff_extended_flow,extend_permuteCode,packed_iff_extended_flow,flow_permutes_iff]

def indexPerm (e : Fin 5 ≃ Fin 5) (n : Nat) : Nat :=
  if h : n<256 then (permuteCode e ⟨n,h⟩).val else 0

theorem indexPerm_small (e : Fin 5 ≃ Fin 5) (n : Nat) (hn : n<256) :
    indexPerm e n=(permuteCode e ⟨n,hn⟩).val := by simp [indexPerm,hn]

theorem indexPerm_bounded (e : Fin 5 ≃ Fin 5) (n : Nat) (hn : n<256) :
    indexPerm e n<256 := by
  rw [indexPerm_small e n hn]
  exact (permuteCode e ⟨n,hn⟩).isLt

theorem actual_label_map (e : Fin 5 ≃ Fin 5) (f : Flux) (b : Branch (Fin 5))
    (h : RealizesBits f b) : RealizesBits (mapReference f (indexPerm e)) (permuteBranch e b) := by
  intro p
  rw [mapReference_exact f _ (indexPerm_bounded e) p.val p.isLt]
  constructor
  · rintro ⟨i,hi,hfi,eip⟩
    have val_eq : (permuteCode e ⟨i,hi⟩).val=p.val := by rwa [indexPerm_small e i hi] at eip
    have pf : permuteCode e ⟨i,hi⟩=p := Fin.ext val_eq
    rw [←pf,packed_permutes]
    exact (h ⟨i,hi⟩).mp hfi
  · intro hp
    let q := permuteCode e.symm p
    have pp : permuteCode e q=p := by
      simpa only [q,Equiv.symm_symm] using permuteCode_inverse e.symm p
    have hq : q∈packed b := (packed_permutes e b q).mp (pp ▸ hp)
    exact ⟨q.val,q.isLt,(h q).mpr hq,(indexPerm_small e q.val q.isLt).trans (congrArg Fin.val pp)⟩

#print axioms packed_permutes
#print axioms actual_label_map
end MarkedTreeCut.FivePalette
