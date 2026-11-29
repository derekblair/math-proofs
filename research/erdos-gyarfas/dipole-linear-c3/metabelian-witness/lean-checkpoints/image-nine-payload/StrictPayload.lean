import LightPayload

namespace NineAdapter
open NineDag IntegerWitnessChecker

/-- Actual published child terms use the whole ordered parent basis then
the branch row. Check exact equality of the term row lists, rather than
repeatedly searching the permitted basis for every summand. -/
def strictUse (d : Nat) (basis : List Row) (key : Row) (w : Witness) : Bool :=
  w.target.length == d && valid w && w.terms.map (fun cr => cr.2) == basis ++ [key]

def strictTransfer (s : ImageSpec) (basis : List Row) (key : Row)
    (ws : List Witness) (childBasis : List Row) : Bool :=
  ws.map Witness.target == childBasis && ws.all (strictUse s.dim basis key)

theorem strictUseImplies {d : Nat} {basis : List Row} {key : Row} {w : Witness}
    (h : strictUse d basis key w = true) : checkUse d (key :: basis) w = true := by
  simp only [strictUse, Bool.and_eq_true, beq_iff_eq] at h
  simp only [checkUse, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h.1,List.all_eq_true.mpr fun qr hqr => by
    apply List.contains_iff_mem.mpr
    have hp : qr.2 ∈ w.terms.map (fun cr => cr.2) :=
      List.mem_map.mpr ⟨qr,hqr,rfl⟩
    rw [h.2,List.mem_append] at hp
    simpa [List.mem_cons,or_comm] using hp⟩

theorem strictTransferImplies {s : ImageSpec} {basis : List Row} {r : Row}
    {ws : List Witness} {B : List Row}
    (h : strictTransfer s basis r ws B = true) :
    checkTransfer s basis r ws ⟨B,none,[],none⟩ = true := by
  simp only [strictTransfer,Bool.and_eq_true,beq_iff_eq] at h
  simp only [checkTransfer,Bool.and_eq_true,beq_iff_eq]
  exact ⟨h.1,List.all_eq_true.mpr (fun w hw => strictUseImplies (List.all_eq_true.mp h.2 w hw))⟩

def checkStrict (s : ImageSpec) (B : BasisTable) (n : Node) (e : Evidence) : Bool :=
  match n.profile,e.returnCert,e.leaf with
  | none,none,some l => e.transfer.isEmpty && checkLeaf s e.basis l
  | some P,some w,none =>
    checkUse s.dim e.basis w && P.keys.length == n.kids.length &&
    e.transfer.length == n.kids.length &&
    ((P.keys.zip n.kids).zip e.transfer).all (fun ((key,j),ws) =>
      match B[j]? with
      | none => false
      | some childBasis => strictTransfer s e.basis key ws childBasis)
  | _,_,_ => false

def strictPayload (s : ImageSpec) (D : Dag) (E : Payload) (B : BasisTable) : Bool :=
  D.size == E.size &&
    (D.toList.zip E.toList).all (fun (n,e) => checkStrict s B n e)

theorem checkStrictImplies {s : ImageSpec} {B : BasisTable} {n : Node} {e : Evidence}
    (h : checkStrict s B n e = true) : checkLight s B n e = true := by
  cases hp : n.profile <;> cases hw : e.returnCert <;> cases hl : e.leaf <;>
    simp only [checkStrict,checkLight,hp,hw,hl,Bool.and_eq_true,beq_iff_eq] at h ⊢ <;>
    try exact h
  refine ⟨h.1,List.all_eq_true.mpr (fun entry he => ?_)⟩
  rcases entry with ⟨⟨key,j⟩,ws⟩
  have hz := List.all_eq_true.mp h.2 ((key,j),ws) he
  cases hB : B[j]? with
  | none => simpa [hB] using hz
  | some child =>
    have he := strictTransferImplies (by simpa only [hB] using hz)
    simpa only [hB] using he

theorem strictImplies {s : ImageSpec} {D : Dag} {E : Payload} {B : BasisTable}
    (hB : B = E.toList.map Evidence.basis)
    (h : strictPayload s D E B = true) : checkPayload s D E = true := by
  apply lightImplies hB
  simp only [strictPayload,lightPayload,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,List.all_eq_true.mpr (fun pair hp => checkStrictImplies
    (List.all_eq_true.mp h.2 pair hp))⟩

#print axioms strictImplies
end NineAdapter
