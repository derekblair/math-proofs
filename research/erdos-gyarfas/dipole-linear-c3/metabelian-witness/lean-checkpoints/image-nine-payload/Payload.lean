import AlgebraAdapter
import AtlasImageChecker

namespace NineAdapter
open NineDag IntegerWitnessChecker AtlasImageChecker

structure ImageSpec where
  modulus : Int
  action : List Row
  first : Row
  second : Row

def ImageSpec.dim (s : ImageSpec) : Nat := s.first.length + 2

def ImageSpec.report (s : ImageSpec) (r ans : Row) : ImageReport :=
  ⟨s.modulus,s.action,s.first,s.second,r,ans⟩

def residueRow (s : ImageSpec) (r : Row) : Bool :=
  r.length == s.dim && (r.drop 2).all (fun p => decide (0 ≤ p ∧ p < s.modulus))

def pureObstruction (s : ImageSpec) (r : Row) : Bool :=
  residueRow s r && r.getD 0 0 == 0 && r.getD 1 0 == 0 &&
  (r.drop 2).any (fun p => p != 0)

def properObstruction (s : ImageSpec) (r : Row) : Bool :=
  residueRow s r &&
  ((r.getD 0 0 == 1 && r.getD 1 0 == 0) ||
   (r.getD 0 0 == 0 && r.getD 1 0 == 1))

inductive Leaf where
  | image (row ans : Row)
  | pureImage (w : Witness)
  | properness (w : Witness)

structure Evidence where
  basis : List Row
  returnCert : Option Witness
  transfer : List (List Witness)
  leaf : Option Leaf

abbrev Payload := Array Evidence

def checkLeaf (s : ImageSpec) (basis : List Row) : Leaf → Bool
  | .image row ans => basis.contains row && ans.length == s.first.length &&
      AtlasImageChecker.valid (s.report row ans)
  | .pureImage w => checkUse s.dim basis w && pureObstruction s w.target
  | .properness w => checkUse s.dim basis w && properObstruction s w.target

def checkTransfer (s : ImageSpec) (basis : List Row) (key : Row)
    (ws : List Witness) (child : Evidence) : Bool :=
  ws.map Witness.target == child.basis &&
  ws.all (checkUse s.dim (key :: basis))

def checkSlot (s : ImageSpec) (E : Payload) (n : Node)
    (P : Profile) (e : Evidence) (k : Nat) : Bool :=
  match P.keys[k]?, n.kids[k]?, e.transfer[k]? with
  | some key,some j,some ws =>
    match E[j]? with
    | some child => checkTransfer s e.basis key ws child
    | none => false
  | _,_,_ => false

def checkEvidence (s : ImageSpec) (E : Payload) (n : Node) (e : Evidence) : Bool :=
  match n.profile, e.returnCert, e.leaf with
  | none, none, some l => e.transfer.isEmpty && checkLeaf s e.basis l
  | some P, some w, none =>
    checkUse s.dim e.basis w && e.transfer.length == n.kids.length &&
    (List.range n.kids.length).all (checkSlot s E n P e)
  | _, _, _ => false

def checkPayload (s : ImageSpec) (D : Dag) (E : Payload) : Bool :=
  D.size == E.size && (List.range D.size).all (fun i =>
    match D[i]?, E[i]? with
      | some n, some e => checkEvidence s E n e
      | _,_ => false)

theorem payloadLookup {s D E} (h : checkPayload s D E = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) :
    ∃ e, E[i]? = some e ∧ checkEvidence s E n e = true := by
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp hn
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 i (List.mem_range.mpr hi)
  cases he : E[i]? with
  | none => simp [hn,he] at H
  | some e => exact ⟨e,rfl,by simpa [hn,he] using H⟩

theorem leafLookup {s E n e}
    (h : checkEvidence s E n e = true) (hp : n.profile = none) :
    ∃ L, e.leaf = some L ∧ checkLeaf s e.basis L = true := by
  cases hr : e.returnCert <;> cases hl : e.leaf <;>
    simp [checkEvidence,hp,hr,hl,Bool.and_eq_true] at h ⊢
  exact h.2

theorem liveLookup {s E n e} {P : Profile}
    (h : checkEvidence s E n e = true) (hp : n.profile = some P) :
    ∃ w, e.returnCert = some w ∧ checkUse s.dim e.basis w = true ∧
      ∀ k < n.kids.length, checkSlot s E n P e k = true := by
  cases hr : e.returnCert <;> cases hl : e.leaf <;>
    simp [checkEvidence,hp,hr,hl,Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1,h.2⟩

theorem slotLookup {s E n P e k j r}
    (h : checkSlot s E n P e k = true)
    (hk : P.keys[k]? = some r) (hj : n.kids[k]? = some j) {child : Evidence}
    (hc : E[j]? = some child) :
    ∃ ws, e.transfer[k]? = some ws ∧ checkTransfer s e.basis r ws child = true := by
  cases ht : e.transfer[k]? with
  | none => simp [checkSlot,hk,hj,ht] at h
  | some ws => exact ⟨ws,rfl,by simpa [checkSlot,hk,hj,ht,hc] using h⟩

theorem transferSound {s : ImageSpec} {G : Type} [AddCommGroup G]
    (ev : Eval s.dim G) (odd : Nat.card G % 2 = 1)
    {basis : List Row} {key : Row} {ws : List Witness} {child : Evidence}
    (hc : checkTransfer s basis key ws child = true)
    (h : Hold ev basis) (hk : Ann ev key) : Hold ev child.basis := by
  simp only [checkTransfer,Bool.and_eq_true,beq_iff_eq] at hc
  intro r hr
  rw [← hc.1] at hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  apply useSound ev odd _ _ (List.all_eq_true.mp hc.2 w hw)
  intro u hu
  rcases List.mem_cons.mp hu with hEq | hh
  · simpa [hEq] using hk
  · exact h u hh

structure LeafSoundness {G : Type} [AddCommGroup G]
    (s : ImageSpec) (ev : Eval s.dim G) : Prop where
  image : ∀ (r : Row) (ans : Row), ans.length = s.first.length →
    (∃ i : Fin ans.length, atCoordinate (s.report r ans) i.val ≠ 0) → ¬ Ann ev r
  pureImage : ∀ r, pureObstruction s r = true → ¬ Ann ev r
  properness : ∀ r, properObstruction s r = true → ¬ Ann ev r

theorem leafSound {s : ImageSpec} {G : Type} [AddCommGroup G]
    (ev : Eval s.dim G) (odd : Nat.card G % 2 = 1)
    (L : LeafSoundness s ev) {basis : List Row} {l : Leaf}
    (hc : checkLeaf s basis l = true) (h : Hold ev basis) : False := by
  cases l with
  | image r ans =>
    simp only [checkLeaf,Bool.and_eq_true,beq_iff_eq] at hc
    exact L.image r ans hc.1.2 (checked_not_all_zero _ hc.2)
      (h r (List.contains_iff_mem.mp hc.1.1))
  | pureImage w =>
    have hc := (Bool.and_eq_true _ _).mp hc
    exact L.pureImage _ hc.2 (useSound ev odd _ _ hc.1 h)
  | properness w =>
    have hc := (Bool.and_eq_true _ _).mp hc
    exact L.properness _ hc.2 (useSound ev odd _ _ hc.1 h)

#print axioms transferSound
#print axioms leafSound
end NineAdapter
