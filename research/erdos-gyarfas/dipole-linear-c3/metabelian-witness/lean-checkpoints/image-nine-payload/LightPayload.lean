import FastPayload

namespace NineAdapter
open NineDag IntegerWitnessChecker

/-- A compact chart's basis-only index, distinct from the much larger
fully dependent arithmetic proof payload. -/
abbrev BasisTable := List (List Row)

def checkLight (s : ImageSpec) (B : BasisTable) (n : Node) (e : Evidence) : Bool :=
  match n.profile,e.returnCert,e.leaf with
  | none,none,some l => e.transfer.isEmpty && checkLeaf s e.basis l
  | some P,some w,none =>
    checkUse s.dim e.basis w && P.keys.length == n.kids.length &&
    e.transfer.length == n.kids.length &&
    ((P.keys.zip n.kids).zip e.transfer).all (fun ((key,j),ws) =>
      match B[j]? with
      | none => false
      | some childBasis => checkTransfer s e.basis key ws ⟨childBasis,none,[],none⟩)
  | _,_,_ => false

def lightPayload (s : ImageSpec) (D : Dag) (E : Payload) (B : BasisTable) : Bool :=
  D.size == E.size &&
    (D.toList.zip E.toList).all (fun (n,e) => checkLight s B n e)

private theorem basisLookup (E : Payload) (B : BasisTable)
    (hB : B = E.toList.map Evidence.basis) (j : Nat) :
    B[j]? = (E[j]?).map Evidence.basis := by
  rw [hB,List.getElem?_map,Array.getElem?_toList]

theorem lightFast (s : ImageSpec) (E : Payload) (B : BasisTable)
    (hB : B = E.toList.map Evidence.basis) (n : Node) (e : Evidence) :
    checkLight s B n e = checkFast s E n e := by
  cases hp : n.profile <;> cases hw : e.returnCert <;> cases hl : e.leaf <;>
    simp only [checkLight,checkFast,hp,hw,hl]
  apply congrArg
  apply congrArg
  funext elem
  rcases elem with ⟨⟨key,j⟩,ws⟩
  simp only [basisLookup E B hB j]
  cases he : E[j]? with
  | none => rfl
  | some ch => rfl

theorem lightImplies {s : ImageSpec} {D : Dag} {E : Payload} {B : BasisTable}
    (hB : B = E.toList.map Evidence.basis)
    (h : lightPayload s D E B = true) : checkPayload s D E = true := by
  apply fastImplies
  simpa only [lightPayload,fastPayload,lightFast s E B hB] using h

#print axioms lightImplies
end NineAdapter
