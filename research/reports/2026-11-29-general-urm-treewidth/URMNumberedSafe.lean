import URMNumbering
import URMJoinForest
import URMEdge

namespace URMForestLift.Reduction.Summary.Bits
open Numbering Piece Finset

variable {b n k m j : ℕ} {E F U : Type}
    [LinearOrder E] [LinearOrder F] [LinearOrder U] [Fintype U]
    {g r : Tree E U} {h z : Tree F U} {B : Finset U}
    {w : E → ℚ ×ₗ Bool} {v : F → ℚ ×ₗ Bool}
    {l : List (U × Option E)} {d : List (U × Option F)}

namespace RowJoin

/-- The semantic double lift puts the right forest first. In the numbered
scan the left block comes first. Swap the tags only on live names. -/
def names (L : Fin m ≃ ↥r.edges) (R : Fin j ≃ ↥z.edges) :
    Fin (m+j) ≃ Subtype (Reduction.active z : F ⊕ ↥r.edges → Prop) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr L R).trans
    ((Equiv.sumComm _ _).trans (tagged z)))

/-- Assume the children have been numbered and their scores aligned to
the code. Compare the actual branch with any full run, without requiring
the intermediate scans to use corresponding tie orders. -/
theorem full_iff [Finite E] [Finite F]
    (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))
    (tr : Trace w B g l r) (ts : Trace v B h d z)
    {a : Set E} {D : Set F}
    (sep : ∀ x ∈ g.vertices, x ∈ h.vertices → x ∈ B)
    (inside : ∀ i ∈ D, (h.ends i).1 ∈ h.vertices ∧ (h.ends i).2 ∈ h.vertices)
    (left : On g.ends w a (fun e => e ∈ g.edges))
    (right : On h.ends v D (fun e => e ∈ h.edges))
    (ok : ∀ i ∈ a, (ofLex (w i)).2 = false → i ∈ g.edges)
    (good : ∀ i ∈ D, (ofLex (v i)).2 = false → i ∈ h.edges)
    (L : Fin m ≃ ↥r.edges) (R : Fin j ≃ ↥z.edges) (f : V b n k ↪ U)
    (lp : ∀ i, Same ((ends s t (finSumFinEquiv (.inl i : Fin m ⊕ Fin j))).map f f) (r.ends (L i).val))
    (rp : ∀ i, Same ((ends s t (finSumFinEquiv (.inr i : Fin m ⊕ Fin j))).map f f) (z.ends (R i).val))
    (lw : ∀ i, w (L i).val = toLex (((c.val (.inr (.inl i))).val : ℚ),!s.2.2.2.1 i))
    (rw' : ∀ i, v (R i).val = toLex (((c.val (.inr (.inr i))).val : ℚ),!t.2.2.2.1 i))
    {u : E ⊕ D → Prop}
    (full : On (Sum.elim g.ends (fun i : D => h.ends i.val))
      (Sum.elim w (fun i => v i.val)) (inputs a) u) :
    (combine s t c).isSome = true ↔
      Safe (glued g (fun i : D => h.ends i.val) w (fun i => v i.val)
        (fun x => (ofLex x).2 = false) id) (inputs a) u := by
  obtain ⟨out,other⟩ := tr.join_exteriors h D sep inside
  obtain ⟨_,small⟩ := finite_run (joinEnds z r) (joinWeights v w r) (Reduction.active z)
  have eq := finiteDoubleSafe tr ts out other left right (fun x => (ofLex x).2 = false)
    id ok good full small
  rw [eq]
  change (scanSlots s.1 (unionCover (decode s) (decode t)) (rank s t c)
    (weights s t c) (ends s t) (terminals n k s.1)).isSome = true ↔ _
  rw [scanSlots_iff]
  refine scan_iff (ends s t) (weights s t c) small (names (r := r) (z := z) L R) f ?_ ?_
  · intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    unfold names
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    cases i with
    | inl i => exact lp i
    | inr i => exact rp i
  · intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    rw [weight_pin]
    unfold names
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    cases i with
    | inl i => exact lw i
    | inr i => exact rw' i

end RowJoin

namespace Edge

open RowJoin

/-- A single additional active bag edge is a one-occurrence exterior.
The selection guard stays separate from the forest test. -/
theorem full_iff [Finite E] (s : Row b n m) (x y : Fin b) (take : Bool)
    (act : Active s x y) (tr : Trace w B g l r) {a : Set E}
    (child : On g.ends w a (fun e => e ∈ g.edges))
    (ok : ∀ i ∈ a, (ofLex (w i)).2 = false → i ∈ g.edges)
    (L : Fin m ≃ ↥r.edges) (f : V b n 0 ↪ U)
    (lp : ∀ i, Same ((pairs s x y (finSumFinEquiv (.inl i : Fin m ⊕ Fin 1))).map f f)
      (r.ends (L i).val))
    (lw : ∀ i, w (L i).val = rational (segment s i))
    (hx : f (embed b n 0 (.inl x)) ∈ B) (hy : f (embed b n 0 (.inl y)) ∈ B)
    {u : E ⊕ Fin 1 → Prop} :
    let q := fun _ : Fin 1 => (f (embed b n 0 (.inl x)),f (embed b n 0 (.inl y)))
    let W := fun _ : Fin 1 => rational (toLex (min (vertexRank s x) (vertexRank s y),!take))
    On (Sum.elim g.ends q) (Sum.elim w W) (inputs a) u →
      ((Edge.branch s x y take).isSome = true ↔ Permitted s x y take ∧
        Piece.Safe (glued g q w W (fun z => (ofLex z).2 = false) id) (inputs a) u) := by
  intro q W full
  have out : Exterior g B q := by
    intro i _ hi _
    exact ⟨fun e => hi (e ▸ hx),fun e => hi (e ▸ hy)⟩
  obtain ⟨_,small⟩ := finite_run (Sum.elim r.ends q) (Sum.elim w W) (Reduction.active r)
  rw [active_iff s x y take act,
    compressedSafe tr out child (fun z => (ofLex z).2 = false) id ok full small]
  let name : Fin (m+1) ≃ Subtype (Reduction.active r : E ⊕ Fin 1 → Prop) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr L (Equiv.refl _)).trans (tagged r))
  refine and_congr_right fun _ => scan_iff (pairs s x y) (scores s x y take) small name f ?_ ?_
  · intro i
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ _).surjective i
    simp only [name,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases i with
    | inl i => exact lp i
    | inr j =>
      left
      simp [pairs,appendOne,q,tagged]
  · intro i
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ _).surjective i
    simp only [name,Equiv.trans_apply,Equiv.symm_apply_apply]
    cases i with
    | inl i => rw [score_old]; exact lw i
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact congrArg rational (score_new s x y take).symm

end Edge
end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.full_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.full_iff
