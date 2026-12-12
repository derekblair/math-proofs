import Payload
namespace NineAdapter
open NineDag IntegerWitnessChecker

/-- Same local statement as checkEvidence, but stream zip-spines in parallel
instead of repeatedly indexing small linked lists. -/
def checkFast (s : ImageSpec) (E : Payload) (n : Node) (e : Evidence) : Bool :=
  match n.profile, e.returnCert, e.leaf with
  | none, none, some l => e.transfer.isEmpty && checkLeaf s e.basis l
  | some P, some w, none =>
    checkUse s.dim e.basis w && P.keys.length == n.kids.length &&
    e.transfer.length == n.kids.length &&
    ((P.keys.zip n.kids).zip e.transfer).all (fun ((key,j),ws) =>
      match E[j]? with
      | none => false
      | some child => checkTransfer s e.basis key ws child)
  | _, _, _ => false

def fastPayload (s : ImageSpec) (D : Dag) (E : Payload) : Bool :=
  D.size == E.size &&
    (D.toList.zip E.toList).all (fun (n,e) => checkFast s E n e)

theorem checkFastImplies {s : ImageSpec} {E : Payload} {n : Node} {e : Evidence}
    (h : checkFast s E n e = true) : checkEvidence s E n e = true := by
  cases hp : n.profile with
  | none =>
    cases hw : e.returnCert <;> cases hl : e.leaf <;>
      simpa [checkFast,checkEvidence,hp,hw,hl] using h
  | some P =>
    cases hw : e.returnCert with
    | none => cases hl : e.leaf <;> simpa [checkFast,checkEvidence,hp,hw,hl] using h
    | some v =>
      cases hl : e.leaf with
      | some l => simpa [checkFast,checkEvidence,hp,hw,hl] using h
      | none =>
        simp only [checkFast,checkEvidence,hp,hw,hl,Bool.and_eq_true,beq_iff_eq] at h ⊢
        refine ⟨⟨h.1.1.1,h.1.2⟩,?_⟩
        apply List.all_eq_true.mpr
        intro i hi0
        have hi := List.mem_range.mp hi0
        have hk : i < P.keys.length := by rwa [h.1.1.2]
        have hw' : i < e.transfer.length := by rwa [h.1.2]
        have hzi : i < ((P.keys.zip n.kids).zip e.transfer).length := by
          simp [List.length_zip,hi,hk,hw']
        have hnum := List.all_eq_true.mp h.2 (((P.keys.zip n.kids).zip e.transfer)[i]) (List.getElem_mem hzi)
        rw [List.getElem_zip,List.getElem_zip] at hnum
        cases hz : E[n.kids[i]]? <;>
          simpa only [checkSlot,List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hw',hz] using hnum

theorem fastImplies {s : ImageSpec} {D : Dag} {E : Payload}
    (h : fastPayload s D E = true) : checkPayload s D E = true := by
  simp only [fastPayload,Bool.and_eq_true,beq_iff_eq] at h
  simp only [checkPayload,Bool.and_eq_true,beq_iff_eq]
  exact ⟨h.1,List.all_eq_true.mpr (fun j hj => by
    have jd := List.mem_range.mp hj
    have je : j < E.size := h.1 ▸ jd
    have hz : j < (D.toList.zip E.toList).length := by
      simp [List.length_zip, jd,je]
    have hr := List.all_eq_true.mp h.2 _ (List.getElem_mem hz)
    rw [List.getElem_zip, Array.getElem_toList, Array.getElem_toList] at hr
    simp only [Array.getElem?_eq_getElem jd,Array.getElem?_eq_getElem je]
    exact checkFastImplies hr)⟩

#print axioms fastImplies
end NineAdapter
