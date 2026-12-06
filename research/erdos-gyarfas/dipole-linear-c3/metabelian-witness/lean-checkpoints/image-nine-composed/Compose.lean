import Payload
import Sound
import TapeBranching

namespace NineAdapter
open IntegerWitnessChecker NineDag

structure Realization {d : Nat} {G V R : Type} [AddCommGroup G]
    (ev : Eval d G) (Adj : V → V → Prop) (holds : R → Prop)
    (P : NineDag.Profile) (w : Witness) where
  actual : MetabelianTape.Profile (S := Site) Adj holds
  length : (prefixes P).length = 2 ^ (actual.exponent + 2)
  returns : Ann ev w.target → holds actual.closeRow
  sites : ∀ i (hi : i < (prefixes P).length),
      (prefixes P)[i].1 = actual.site (actual.vertex i)
  collision : ∀ i j (hi : i < (prefixes P).length) (hj : j < (prefixes P).length),
      holds (actual.collisionRow i j) →
      Ann ev (canon (rowDiff ((prefixes P)[i]).2 ((prefixes P)[j]).2))

theorem childOfCollision {s : ImageSpec} {G : Type} [AddCommGroup G]
    (ev : Eval s.dim G) (odd : Nat.card G % 2 = 1)
    {D : Dag} {E : Payload} (hD : checkDag D = true) (hE : checkPayload s D E = true)
    {idx : Nat} {n : Node} (hn : D[idx]? = some n)
    {e : Evidence} (he : E[idx]? = some e)
    {P : NineDag.Profile} (hp : n.profile = some P)
    (hBasis : Hold ev e.basis)
    (i j : Nat) (hi : i < (prefixes P).length) (hj : j < (prefixes P).length)
    (hij : i < j) (same : ((prefixes P)[i]).1 = ((prefixes P)[j]).1)
    (zero : Ann ev (canon (rowDiff ((prefixes P)[i]).2 ((prefixes P)[j]).2))) :
    ∃ (k j' : Nat) (target : Node) (child : Evidence),
      P.keys[k]? = some (canon (rowDiff ((prefixes P)[i]).2 ((prefixes P)[j]).2)) ∧
      n.kids[k]? = some j' ∧ D[j']? = some target ∧ E[j']? = some child ∧
      n.rank < target.rank ∧ Hold ev child.basis := by
  let r := canon (rowDiff ((prefixes P)[i]).2 ((prefixes P)[j]).2)
  have ck := (profilesSound hD hn).1 P hp
  have hr : r ∈ sameSiteRows P := by
    have hx : r ∈ P.keys := every_collision_key ck i j hi hj hij same
    rwa [(checked_keys ck).1, mem_computedKeys] at hx
  obtain ⟨k,j',target,hKey,hKid,hTarget,hRank⟩ := (branchSound hD hn hp r).mp hr
  obtain ⟨child,hChild,_⟩ := payloadLookup hE hTarget
  obtain ⟨e',he',hc⟩ := payloadLookup hE hn
  have : e' = e := Option.some.inj (he'.symm.trans he)
  subst e'
  obtain ⟨_,_,_,hSlots⟩ := liveLookup hc hp
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hKid
  obtain ⟨ws,_,hTransfer⟩ := slotLookup (hSlots k hlt) hKey hKid hChild
  exact ⟨k,j',target,child,hKey,hKid,hTarget,hChild,hRank,
    transferSound ev odd hTransfer hBasis zero⟩

/-- Actual finite chart proof once the literal tape rows are realized.
    Terminal, return, and child calculations belong to the checked payload. -/
theorem chartSound {s : ImageSpec} {G V R : Type} [AddCommGroup G]
    (ev : Eval s.dim G) (odd : Nat.card G % 2 = 1)
    (Adj : V → V → Prop) (holds : R → Prop)
    {D : Dag} {E : Payload} (hD : checkDag D = true) (hE : checkPayload s D E = true)
    (leafModel : LeafSoundness s ev)
    (realize : ∀ (idx : Nat) (n : Node) (e : Evidence) (P : NineDag.Profile) (w : Witness), D[idx]? = some n → E[idx]? = some e →
      n.profile = some P → e.returnCert = some w →
      Nonempty (Realization ev Adj holds P w))
    {start : Nat} {rootNode : Node} {rootEvidence : Evidence}
    (hnRoot : D[start]? = some rootNode) (heRoot : E[start]? = some rootEvidence)
    (hRoot : Hold ev rootEvidence.basis) : MetabelianTape.ExistsDyadicCycle Adj := by
  let Good (i : Nat) := ∀ e, E[i]? = some e → Hold ev e.basis →
    MetabelianTape.ExistsDyadicCycle Adj
  have main : Good start := bottomUp hD Good (fun idx n hn ih => by
    intro e he hBasis
    obtain ⟨e',he',checked⟩ := payloadLookup hE hn
    have : e' = e := Option.some.inj (he'.symm.trans he)
    subst e'
    cases hp : n.profile with
    | none =>
      obtain ⟨l,_,hc⟩ := leafLookup checked hp
      exact (leafSound ev odd leafModel hc hBasis).elim
    | some P =>
      obtain ⟨w,hw,hReturn,_⟩ := liveLookup checked hp
      obtain ⟨A⟩ := realize idx n e P w hn he hp hw
      let p := A.actual
      have hre := A.returns (useSound ev odd _ _ hReturn hBasis)
      by_cases inj : ∀ i j, i < j → j < 2 ^ (p.exponent + 2) → p.vertex i ≠ p.vertex j
      · exact p.simple hre inj
      · have clash : ∃ i j, i < j ∧ j < 2 ^ (p.exponent+2) ∧ p.vertex i = p.vertex j := by
          apply Classical.byContradiction
          intro H
          apply inj
          intro i j hi hj eq
          exact H ⟨i,j,hi,hj,eq⟩
        obtain ⟨i,j,hij,hj,eq⟩ := clash
        have hj' : j < (prefixes P).length := A.length.symm ▸ hj
        have hi' : i < (prefixes P).length := Nat.lt_trans hij hj'
        have sites : ((prefixes P)[i]).1 = ((prefixes P)[j]).1 := by
          rw [A.sites i hi', A.sites j hj', eq]
        have row := A.collision i j hi' hj' (p.collision i j hij hj eq)
        obtain ⟨_,j',_,child,_,kid,_,hc,_,holdsChild⟩ :=
          childOfCollision ev odd hD hE hn he hp hBasis i j hi' hj' hij sites row
        obtain ⟨_,hiKid⟩ := List.getElem?_eq_some_iff.mp kid
        exact ih j' (List.mem_of_getElem hiKid) child hc holdsChild) hnRoot
  exact main rootEvidence heRoot hRoot

#print axioms childOfCollision
#print axioms chartSound
end NineAdapter
