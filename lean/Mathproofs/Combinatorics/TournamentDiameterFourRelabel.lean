import Mathproofs.Combinatorics.TournamentDiameterFourDriver
import Batteries.Data.List.Perm

/-! Stable-index sorting and arc-level relabeling for fully crossed trees. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament)
open Sumner.SignedWing (WingVertex WingArc)

/-- Sort the sizes, but carry a true index permutation even when sizes
    repeat. In particular no collapse of equal-size arms is possible. -/
theorem exists_descending_bundle_reindex (n : ℕ) (d : Fin n → ℕ) :
    ∃ e : Fin n ≃ Fin n,
      (List.ofFn (fun i => d (e i))).Pairwise (fun a b : ℕ => b ≤ a) ∧
      (∑ i : Fin n, d (e i)) = ∑ i : Fin n, d i := by
  let base := List.ofFn d
  let le : ℕ → ℕ → Bool := fun a b => decide (b ≤ a)
  let sorted := base.mergeSort le
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    have ab : b ≤ a := by simpa [le] using hab
    have bc : c ≤ b := by simpa [le] using hbc
    simpa [le] using bc.trans ab
  have total : ∀ a b, (le a b || le b a) = true := by
    intro a b
    rcases le_total b a with h | h <;> simp [le,h]
  have ordered : sorted.Pairwise (fun a b : ℕ => b ≤ a) := by
    simpa [sorted,le] using List.pairwise_mergeSort trans total base
  have p : sorted.Perm base := List.mergeSort_perm base le
  have baseLen : base.length = n := List.length_ofFn
  have sortLen : sorted.length = n := p.length_eq.trans baseLen
  let hs : Fin n ≃ Fin sorted.length := finCongr sortLen.symm
  let hb : Fin base.length ≃ Fin n := finCongr baseLen
  let E := Equiv.ofBijective p.idxBij ⟨p.idxBij_injective,p.idxBij_surjective⟩
  let e : Fin n ≃ Fin n := hs.trans (E.trans hb)
  have value (i : Fin n) : d (e i) = sorted[(hs i).val] := by
    have h := p.getElem_idxBij_eq_getElem (hs i)
    change base[(p.idxBij (hs i)).val] = sorted[(hs i).val] at h
    have h' : (List.ofFn d)[(p.idxBij (hs i)).val]'(
        (p.idxBij (hs i)).isLt) =
          sorted[(hs i).val] := h
    have bound : (p.idxBij (hs i)).val < n :=
      (p.idxBij (hs i)).isLt.trans_le (Nat.le_of_eq baseLen)
    change d (⟨(p.idxBij (hs i)).val, bound⟩ : Fin n) = sorted[(hs i).val]
    simpa only [List.getElem_ofFn] using h'
  have eq : List.ofFn (fun i => d (e i)) = sorted := by
    apply List.ext_getElem
    · simp [sortLen]
    · intro i hi₁ hi₂
      have hi : i < n := by simpa using hi₁
      rw [List.getElem_ofFn]
      simpa [hs] using value (⟨i,hi⟩ : Fin n)
  exact ⟨e,eq.symm ▸ ordered,Fintype.sum_equiv e (fun i => d (e i)) d (fun _ => rfl)⟩

/-- Preserve the central label, changing both kinds of arm indices by
    their corresponding permutation. -/
def reindexCrossCore {a b : ℕ} (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a) :
    CrossCore a b ≃ CrossCore a b :=
  Equiv.optionCongr (Equiv.sumCongr ey ex)

private def wingSigma {K : Type*} (d e : K → ℕ) :
    WingVertex d e ≃ K ⊕ ((Σ k : K, Fin (d k)) ⊕ (Σ k : K, Fin (e k))) where
  toFun
    | .heart k => .inl k
    | .incoming k i => .inr (.inl ⟨k,i⟩)
    | .outgoing k i => .inr (.inr ⟨k,i⟩)
  invFun
    | .inl k => .heart k
    | .inr (.inl ⟨k,i⟩) => .incoming k i
    | .inr (.inr ⟨k,i⟩) => .outgoing k i
  left_inv w := by cases w <;> rfl
  right_inv w := by
    cases w with
    | inl _ => rfl
    | inr s => cases s with
      | inl s => cases s; rfl
      | inr s => cases s; rfl

private theorem leftDemandEq {a b : ℕ} (x : Fin b → ℕ)
    (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a) (k : CrossCore a b) :
    crossIn (fun i => x (ex i)) k = crossIn x (reindexCrossCore ex ey k) := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem rightDemandEq {a b : ℕ} (y : Fin a → ℕ)
    (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a) (k : CrossCore a b) :
    crossOut (fun i => y (ey i)) k = crossOut y (reindexCrossCore ex ey k) := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

/-- Exact finite bijection on all vertices, including each individual
    ordinal leaf inside its bundle. -/
def crossedVertexRelabel {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a) :
    WingVertex (crossIn (fun i => x (ex i))) (crossOut (fun i => y (ey i))) ≃
      WingVertex (crossIn x) (crossOut y) :=
  let h := reindexCrossCore ex ey
  let L := h.sigmaCongr (fun k => Equiv.cast (congrArg Fin (leftDemandEq x ex ey k)))
  let R := h.sigmaCongr (fun k => Equiv.cast (congrArg Fin (rightDemandEq y ex ey k)))
  (wingSigma _ _).trans
    ((Equiv.sumCongr h (Equiv.sumCongr L R)).trans (wingSigma _ _).symm)

/-- Every original arc is the image of an arc with the new index
    labels; no adjacency, reversal or degree assumptions are needed. -/
theorem crossedArc_has_relabel_preimage {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a)
    {u v : WingVertex (crossIn x) (crossOut y)}
    (h : WingArc (CrossArc a b) (crossIn x) (crossOut y) u v) :
    ∃ p q, crossedVertexRelabel x y ex ey p = u ∧
      crossedVertexRelabel x y ex ey q = v ∧
      WingArc (CrossArc a b) (crossIn (fun i => x (ex i)))
        (crossOut (fun i => y (ey i))) p q := by
  cases h with
  | heart h =>
    cases h with
    | source j =>
      obtain ⟨k,rfl⟩ := ey.surjective j
      exact ⟨.heart (some (.inl k)),.heart none,rfl,rfl,.heart (.source k)⟩
    | sink j =>
      obtain ⟨k,rfl⟩ := ex.surjective j
      exact ⟨.heart none,.heart (some (.inr k)),rfl,rfl,.heart (.sink k)⟩
  | incoming k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inl _ => exact Fin.elim0 i
      | inr j =>
        obtain ⟨k,rfl⟩ := ex.surjective j
        exact ⟨.incoming (some (.inr k)) i,.heart (some (.inr k)),rfl,rfl,
          @WingArc.incoming (CrossCore a b) (CrossArc a b)
            (crossIn (fun i => x (ex i))) (crossOut (fun i => y (ey i))) (some (.inr k)) i⟩
  | outgoing k i =>
    cases k with
    | none => exact Fin.elim0 i
    | some k =>
      cases k with
      | inr _ => exact Fin.elim0 i
      | inl j =>
        obtain ⟨k,rfl⟩ := ey.surjective j
        exact ⟨.heart (some (.inl k)),.outgoing (some (.inl k)) i,rfl,rfl,
          @WingArc.outgoing (CrossCore a b) (CrossArc a b)
            (crossIn (fun i => x (ex i))) (crossOut (fun i => y (ey i))) (some (.inl k)) i⟩

variable {V : Type*} [DecidableEq V]

/-- Relabel an actual host copy of the reordered tree back to the original
    labels. The proof composes the injection with the inverse label map. -/
theorem crossed_copy_of_relabel (A : V → V → Prop) (host : Finset V)
    {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (ex : Fin b ≃ Fin b) (ey : Fin a ≃ Fin a)
    (copy : CrossedHostCopy A host (fun i => x (ex i)) (fun i => y (ey i))) :
    CrossedHostCopy A host x y := by
  obtain ⟨F,hF⟩ := copy
  let E := crossedVertexRelabel x y ex ey
  let G : WingVertex (crossIn x) (crossOut y) ↪ ↥host :=
    ⟨fun w => F (E.symm w), by
      intro u v huv
      exact E.symm.injective (F.injective huv)⟩
  refine ⟨G,?_⟩
  intro u v h
  obtain ⟨p,q,hp,hq,hArc⟩ := crossedArc_has_relabel_preimage x y ex ey h
  have hp' : E.symm u = p := by
    rw [← hp]
    exact E.symm_apply_apply p
  have hq' : E.symm v = q := by
    rw [← hq]
    exact E.symm_apply_apply q
  change A (F (E.symm u)).val (F (E.symm v)).val
  rw [hp',hq']
  exact hF p q hArc

#print axioms Sumner.DiameterFour.exists_descending_bundle_reindex
#print axioms Sumner.DiameterFour.crossedVertexRelabel
#print axioms Sumner.DiameterFour.crossedArc_has_relabel_preimage
#print axioms Sumner.DiameterFour.crossed_copy_of_relabel

end Sumner.DiameterFour
