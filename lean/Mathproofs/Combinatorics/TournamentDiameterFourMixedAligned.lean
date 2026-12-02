import Mathproofs.Combinatorics.TournamentDiameterFourMixedCore
import Mathlib.Logic.Equiv.Fin.Basic
import Mathproofs.Combinatorics.TournamentDiameterFourOriginalLabels

/-! Actual leaf placement for a mixed-core tree with an aligned incoming leaf. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders
open Sumner.SignedWing (WingVertex WingArc)

variable {V : Type*} [DecidableEq V]

private def splitAligned {K : Type*} {n z : ℕ} :
    Option K → Option (K ⊕ (Fin n ⊕ Fin z))
  | none => none
  | some k => some (.inl k)

private def splitCross {K : Type*} {n z : ℕ} (i : Fin n) :
    Option (K ⊕ (Fin n ⊕ Fin z)) := some (.inr (.inl i))

private def splitZero {K : Type*} {n z : ℕ} (i : Fin z) :
    Option (K ⊕ (Fin n ⊕ Fin z)) := some (.inr (.inr i))

/-- Convert the disjoint exhaustive support partition to the actual
    proof's priority allocator. Its aligned buffer can be zero or one. -/
private theorem make_priority {K C : Type*} [Fintype K] [Fintype C]
    {n z : ℕ} (h : Option (K ⊕ (Fin n ⊕ Fin z)) ≃ C)
    (d : C → ℕ) (pool : C → Finset V) (buffer : ℕ)
    (pos : ∀ i, 0 < d (h (splitCross i)))
    (zero : ∀ i, d (h (splitZero i)) = 0)
    (pays : buffer ≤ ∑ i : Option K, d (h (splitAligned i)))
    (crossRoom : ∀ i : Fin n, (∑ j : C, d j) ≤
      (pool (h (splitCross i))).card+i.val+buffer)
    (alignRoom : ∀ i : Option K, (∑ j : C, d j) ≤ (pool (h (splitAligned i))).card) :
    Nonempty (PriorityWing n (Fintype.card (Option K)) d pool) := by
  classical
  let e := (Fintype.equivFin (Option K)).symm
  let lab : Fin n ⊕ Fin (Fintype.card (Option K)) → C
    | .inl i => h (splitCross i)
    | .inr i => h (splitAligned (e i))
  have labInj : Function.Injective lab := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hh : (some (Sum.inr (Sum.inl i)) : Option (K ⊕ (Fin n ⊕ Fin z))) =
            some (Sum.inr (Sum.inl j)) := h.injective he
        cases hh
        rfl
      | inr j =>
        have hh := h.injective he
        change some (Sum.inr (Sum.inl i)) = splitAligned (e j) at hh
        cases he' : e j <;> simp [he',splitAligned] at hh
    | inr i =>
      cases j with
      | inl j =>
        have hh := h.injective he
        change splitAligned (e i) = some (Sum.inr (Sum.inl j)) at hh
        cases he' : e i <;> simp [he',splitAligned] at hh
      | inr j =>
        have hh := h.injective he
        change splitAligned (e i) = splitAligned (e j) at hh
        have injA : Function.Injective
            (splitAligned : Option K → Option (K ⊕ (Fin n ⊕ Fin z))) := by
          intro x y hxy
          cases x <;> cases y <;> simpa [splitAligned] using hxy
        exact congrArg Sum.inr (e.injective (injA hh))
  have cover (k : C) (hk : 0 < d k) : ∃ j, lab j = k := by
    obtain ⟨j,rfl⟩ := h.surjective k
    cases j with
    | none => exact ⟨.inr (e.symm none),by simp [lab,splitAligned]⟩
    | some j =>
      cases j with
      | inl j => exact ⟨.inr (e.symm (some j)),by simp [lab,splitAligned]⟩
      | inr j =>
        cases j with
        | inl i => exact ⟨.inl i,rfl⟩
        | inr i =>
          change 0 < d (h (splitZero i)) at hk
          rw [zero i] at hk
          exact (Nat.lt_irrefl 0 hk).elim
  have aligned_total :
      (∑ i : Fin (Fintype.card (Option K)), d (lab (.inr i))) =
        ∑ i : Option K, d (h (splitAligned i)) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have total :
      (∑ i : Fin n, d (lab (.inl i)))+
        (∑ i : Fin (Fintype.card (Option K)), d (lab (.inr i))) = ∑ i : C, d i := by
    rw [aligned_total,← Fintype.sum_equiv h (fun i => d (h i)) d (fun _ => rfl)]
    simp [lab,splitAligned,splitCross,Fintype.sum_option,Fintype.sum_sum_type,
      show ∀ i : Fin z, d (h (some (.inr (.inr i)))) = 0 from zero,
      Nat.add_comm,Nat.add_assoc]
  refine ⟨⟨⟨lab,labInj⟩,cover,pos,buffer,?_,?_,?_⟩⟩
  · change buffer ≤ ∑ i : Fin (Fintype.card (Option K)), d (lab (.inr i))
    rw [aligned_total]
    exact pays
  · intro i
    change (∑ j : Fin n, d (lab (.inl j)))+
      (∑ j : Fin (Fintype.card (Option K)), d (lab (.inr j))) ≤ _
    rw [total]
    exact crossRoom i
  · intro i
    change (∑ j : Fin n, d (lab (.inl j)))+
      (∑ j : Fin (Fintype.card (Option K)), d (lab (.inr j))) ≤ _
    rw [total]
    exact alignRoom (e i)

abbrev MixedCore (sc sa tc ta : ℕ) :=
  Option ((Fin sc ⊕ Fin sa) ⊕ (Fin tc ⊕ Fin ta))

/-- Total leaves aligned with incoming arms, including leaves of the center. -/
def mixedAlignedIn {sc sa tc ta : ℕ} (d : MixedCore sc sa tc ta → ℕ) : ℕ :=
  d none + ∑ i : Fin sc ⊕ Fin sa, d (some (.inl i))

/-- Total leaves aligned with outgoing arms, including leaves of the center. -/
def mixedAlignedOut {sc sa tc ta : ℕ} (d : MixedCore sc sa tc ta → ℕ) : ℕ :=
  d none + ∑ i : Fin tc ⊕ Fin ta, d (some (.inr i))

def mixedArc {S D : Type*} : Option (S ⊕ D) → Option (S ⊕ D) → Prop
  | some (.inl _), none => True
  | none, some (.inr _) => True
  | _, _ => False

/-- The actual mixed-center embedding when there is one aligned incoming
    unit. Crossing supports are enumerated first on their own side only.
    Aligned leaf demands at arms and center are entirely unrestricted. -/
theorem mixed_aligned_in_embedding (A : V → V → Prop) [DecidableRel A]
    (T : Tournament A) (host : Finset V) (sc sa tc ta : ℕ)
    (din dout : MixedCore sc sa tc ta → ℕ)
    (asrc : 0 < sc+sa)
    (inPositive : ∀ i : Fin tc, 0 < din (some (.inr (.inl i))))
    (inZero : ∀ i : Fin ta, din (some (.inr (.inr i))) = 0)
    (outPositive : ∀ i : Fin sc, 0 < dout (some (.inl (.inl i))))
    (outZero : ∀ i : Fin sa, dout (some (.inl (.inr i))) = 0)
    (inAligned : 0 < mixedAlignedIn din)
    (size : host.card =
      2*(∑ k, din k)+2*((sc+sa)+(tc+ta))+2*(∑ k, dout k)) :
    ∃ e : WingVertex din dout ↪ ↥host,
      ∀ u v, WingArc mixedArc din dout u v → A (e u).val (e v).val := by
  classical
  let K := MixedCore sc sa tc ta
  let I := ∑ k, din k
  let O := ∑ k, dout k
  obtain ⟨c,s,t,L,R,hc,hs,ht,ne,hL,hR,sep,cl,cr,saFree,taFree,ci,co,si,tOut,so,ti⟩ :=
    mixed_core_median_pools A T host I O (sc+sa) (tc+ta) asrc size
  let sr : Fin sc ⊕ Fin sa ≃ Fin (sc+sa) := finSumFinEquiv
  let tr : Fin tc ⊕ Fin ta ≃ Fin (tc+ta) := finSumFinEquiv
  have nsc (i : Fin (sc+sa)) : s i ≠ c := fun e => T.irrefl c (e ▸ (hs i).2)
  have ntc (i : Fin (tc+ta)) : t i ≠ c := fun e => T.irrefl c (e ▸ (ht i).2)
  let f₀ : K → V
    | none => c
    | some (.inl i) => s (sr i)
    | some (.inr i) => t (tr i)
  have fi : Function.Injective f₀ := by
    intro j k he
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k =>
        cases k with
        | inl i => exact (nsc (sr i) he.symm).elim
        | inr i => exact (ntc (tr i) he.symm).elim
    | some j =>
      cases k with
      | none =>
        cases j with
        | inl i => exact (nsc (sr i) he).elim
        | inr i => exact (ntc (tr i) he).elim
      | some k =>
        cases j with
        | inl i =>
          cases k with
          | inl j => exact congrArg (fun x => some (Sum.inl x)) (sr.injective (s.injective he))
          | inr j => exact (ne (sr i) (tr j) he).elim
        | inr i =>
          cases k with
          | inl j => exact (ne (sr j) (tr i) he.symm).elim
          | inr j => exact congrArg (fun x => some (Sum.inr x)) (tr.injective (t.injective he))
  let f : K ↪ V := ⟨f₀,fi⟩
  let pI (j : K) := inPool A L (f j)
  let pO (j : K) := outPool A R (f j)
  have pIC (i : Fin tc) : I ≤ (pI (some (.inr (.inl i)))).card+i.val+1 := by
    have h := ti (tr (.inl i))
    change I ≤ (pI (some (.inr (.inl i)))).card+(tr (.inl i)).val+1 at h
    simpa [tr,finSumFinEquiv_apply_left] using h
  have pOC (i : Fin sc) : O ≤ (pO (some (.inl (.inl i)))).card+i.val+0 := by
    have h := so (sr (.inl i))
    change O ≤ (pO (some (.inl (.inl i)))).card+(sr (.inl i)).val at h
    simpa [sr,finSumFinEquiv_apply_left] using h
  have pIA (i : Option (Fin sc ⊕ Fin sa)) : I ≤ (pI (splitAligned i)).card := by
    cases i with
    | none => exact ci
    | some i => exact si (sr i)
  let rev : Option ((Fin tc ⊕ Fin ta) ⊕ (Fin sc ⊕ Fin sa)) ≃ K :=
    Equiv.optionCongr (Equiv.sumComm _ _)
  have pOA (i : Option (Fin tc ⊕ Fin ta)) : O ≤ (pO (rev (splitAligned i))).card := by
    cases i with
    | none => exact co
    | some i => exact tOut (tr i)
  have aligned : 1 ≤ ∑ k : Option (Fin sc ⊕ Fin sa), din (splitAligned k) := by
    simp only [Fintype.sum_option,splitAligned]
    change 0 < mixedAlignedIn din
    exact inAligned
  obtain ⟨wi⟩ := make_priority (Equiv.refl K) din pI 1 inPositive inZero aligned pIC pIA
  obtain ⟨wo⟩ := make_priority rev dout pO 0 outPositive outZero (Nat.zero_le _) pOC pOA
  have hostCore (j : K) : f j ∈ host := by
    cases j with
    | none => exact hc
    | some j =>
      cases j with
      | inl i => exact (hs (sr i)).1
      | inr i => exact (ht (tr i)).1
  have arcCore (j k : K) (e : mixedArc j k) : A (f j) (f k) := by
    cases j with
    | none =>
      cases k with
      | none => exact False.elim e
      | some k =>
        cases k with
        | inl _ => exact False.elim e
        | inr i => exact (ht (tr i)).2
    | some j =>
      cases j with
      | inr _ => exact False.elim e
      | inl j =>
        cases k with
        | none => exact (hs (sr j)).2
        | some _ => exact False.elim e
  have free (j : K) : f j ∉ L ∧ f j ∉ R := by
    cases j with
    | none => exact ⟨cl,cr⟩
    | some j =>
      cases j with
      | inl j => exact saFree (sr j)
      | inr j => exact taFree (tr j)
  exact attach_ranked_aligned_wings A mixedArc host L R f hostCore arcCore din dout pI pO
    _ _ _ _ wi wo sep
    (fun _ _ hz => (Finset.mem_filter.mp hz).1)
    (fun _ _ hz => (Finset.mem_filter.mp hz).1)
    (fun i => (free i).1) (fun i => (free i).2)
    (fun _ _ hz => ⟨hL (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)
    (fun _ _ hz => ⟨hR (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)

private def swapWings {K : Type*} {di do' : K → ℕ} :
    WingVertex di do' ≃ WingVertex do' di where
  toFun
    | .heart k => .heart k
    | .incoming k i => .outgoing k i
    | .outgoing k i => .incoming k i
  invFun
    | .heart k => .heart k
    | .incoming k i => .outgoing k i
    | .outgoing k i => .incoming k i
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

/-- Both aligned signs at the sharp host size, using whichever exists. -/
theorem mixed_aligned_embedding (A : V → V → Prop) [DecidableRel A]
    (T : Tournament A) (host : Finset V) (sc sa tc ta : ℕ)
    (din dout : MixedCore sc sa tc ta → ℕ)
    (asrc : 0 < sc+sa) (bsnk : 0 < tc+ta)
    (inPositive : ∀ i : Fin tc, 0 < din (some (.inr (.inl i))))
    (inZero : ∀ i : Fin ta, din (some (.inr (.inr i))) = 0)
    (outPositive : ∀ i : Fin sc, 0 < dout (some (.inl (.inl i))))
    (outZero : ∀ i : Fin sa, dout (some (.inl (.inr i))) = 0)
    (aligned : 0 < mixedAlignedIn din ∨ 0 < mixedAlignedOut dout)
    (size : host.card =
      2*(∑ k, din k)+2*((sc+sa)+(tc+ta))+2*(∑ k, dout k)) :
    ∃ e : WingVertex din dout ↪ ↥host,
      ∀ u v, WingArc mixedArc din dout u v → A (e u).val (e v).val := by
  rcases aligned with ia | oa
  · exact mixed_aligned_in_embedding A T host sc sa tc ta din dout asrc inPositive
      inZero outPositive outZero ia size
  let K := MixedCore sc sa tc ta
  let J := MixedCore tc ta sc sa
  let rev : J ≃ K := Equiv.optionCongr (Equiv.sumComm _ _)
  let di (k : J) := dout (rev k)
  let do' (k : J) := din (rev k)
  let B := oppositeArc A
  letI : DecidableRel B := oppositeArc_decidable A
  have TB : Tournament B := oppositeTournament T
  have a' : 0 < mixedAlignedIn di := by
    change 0 < mixedAlignedOut dout
    exact oa
  have dsum : (∑ k, di k) = ∑ k, dout k :=
    Fintype.sum_equiv rev di dout (fun _ => rfl)
  have osum : (∑ k, do' k) = ∑ k, din k :=
    Fintype.sum_equiv rev do' din (fun _ => rfl)
  have size' : host.card =
      2*(∑ k, di k)+2*((tc+ta)+(sc+sa))+2*(∑ k, do' k) := by
    rw [dsum,osum]
    omega
  obtain ⟨f,hf⟩ := mixed_aligned_in_embedding B TB host tc ta sc sa di do' bsnk
    outPositive outZero inPositive inZero a' size'
  have reqI (k : K) : dout k = di (rev.symm k) := by simp [di]
  have reqO (k : K) : din k = do' (rev.symm k) := by simp [do']
  have arc (j k : K) : mixedArc k j ↔ mixedArc (rev.symm j) (rev.symm k) := by
    cases j with
    | none => cases k with
      | none => rfl
      | some k => cases k <;> rfl
    | some j => cases k with
      | none => cases j <;> rfl
      | some k => cases j <;> cases k <;> rfl
  let P : WingVertex dout din ≃ WingVertex di do' := layoutMap rev.symm reqI reqO
  let W : WingVertex din dout ≃ WingVertex dout din := swapWings
  let g := (W.trans P).toEmbedding.trans f
  refine ⟨g,?_⟩
  intro u v he
  change B (f (P (W v))).val (f (P (W u))).val
  apply hf
  apply (layoutMap_exact rev.symm reqI reqO arc _ _).mp
  cases he with
  | heart e => exact .heart e
  | incoming k i => exact @WingArc.outgoing K (fun j k => mixedArc k j) dout din k i
  | outgoing k i => exact @WingArc.incoming K (fun j k => mixedArc k j) dout din k i

#print axioms Sumner.DiameterFour.mixed_aligned_in_embedding
#print axioms Sumner.DiameterFour.mixed_aligned_embedding
end Sumner.DiameterFour
