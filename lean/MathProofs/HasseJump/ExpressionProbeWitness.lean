import MathProofs.HasseJump.ExpressionProbe
import Mathlib.Data.Finset.Max

/-! # Small sets of distinguishing vertices on both sides of a cut

Each new observation that separates a tied pair strictly refines the
partition into observed rows. In the other direction a representative
of each full row suffices, with the two orientations exchanged.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

variable {V : Type} [DecidableEq V]

private def projectRow (T : Finset V) (r : Finset V × Finset V) :=
  (r.1 ∩ T, r.2 ∩ T)

variable [Fintype V] (G : V → V → Prop) [DecidableRel G] (S : Finset V)

private theorem projection {T U : Finset V} (sub : T ⊆ univ \ U) (x : V) :
    projectRow T (row G U x) = row G (univ \ T) x := by
  apply Prod.ext <;> ext z <;> by_cases hz : z ∈ T
  · simp [projectRow,row,hz,(mem_sdiff.mp (sub hz)).2]
  · simp [projectRow,row,hz]
  · simp [projectRow,row,hz,(mem_sdiff.mp (sub hz)).2]
  · simp [projectRow,row,hz]

private theorem projected {T U : Finset V} (sub : T ⊆ univ \ U) :
    (S.image (row G U)).image (projectRow T) = S.image (row G (univ \ T)) := by
  rw [image_image]
  apply image_congr
  intro x _
  exact projection G sub x

private theorem refine_rows : ∃ T, Tests G S T ∧ T.card ≤ load G S := by
  let good := (univ \ S).powerset.filter fun T =>
    T.card ≤ (S.image (row G (univ \ T))).card
  have empty : ∅ ∈ good := by simp [good]
  obtain ⟨T,hT,top⟩ := exists_max_image good Finset.card ⟨∅,empty⟩
  obtain ⟨sub,size⟩ := mem_filter.mp hT
  have out := mem_powerset.mp sub
  refine ⟨T,⟨disjoint_left.mpr fun _ hx ht => (mem_sdiff.mp (out ht)).2 hx,?_⟩,?_⟩
  · intro x hx y hy agree z hz
    by_cases seen : z ∈ T
    · exact agree _ seen
    let U := univ \ insert z T
    have keep : T ⊆ univ \ U := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hv)⟩
    have bound : (S.image (row G U)).card ≤ T.card := by
      by_contra! more
      have big : insert z T ∈ good := by
        refine mem_filter.mpr ⟨mem_powerset.mpr
          (insert_subset (mem_sdiff.mpr ⟨mem_univ _,hz⟩) out),?_⟩
        rw [card_insert_of_notMem seen]
        exact more
      have impossible := top _ big
      rw [card_insert_of_notMem seen] at impossible
      omega
    have inj : Set.InjOn (projectRow T) ↑(S.image (row G U)) := by
      apply card_image_iff.mp
      refine le_antisymm card_image_le ?_
      rw [projected G S keep]
      exact bound.trans size
    have eq : row G U x = row G U y := by
      apply inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [projection G keep,projection G keep]
      exact (same G).mpr fun v hv => agree v (by simpa using hv)
    exact (same G).mp eq z (by simp [U])
  · apply size.trans
    rw [← projected G S out]
    exact card_image_le

private theorem transpose_rows :
    ∃ U, Tests G (univ \ S) U ∧ U.card ≤ load G S := by
  let rows := S.image (row G S)
  have pick (r : ↥rows) : ∃ x ∈ S, row G S x = r.val := mem_image.mp r.property
  choose rep inside profile using pick
  refine ⟨rows.attach.image rep,⟨?_,?_⟩,?_⟩
  · apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hu
    exact (mem_sdiff.mp hx).2 (inside r)
  · intro x hx y hy agree z hz
    have mem : z ∈ S := by simpa using hz
    let r : ↥rows := ⟨row G S z,mem_image_of_mem _ mem⟩
    have eq : row G S (rep r) = row G S z := profile r
    have a := (same G).mp eq x (mem_sdiff.mp hx).2
    have b := (same G).mp eq y (mem_sdiff.mp hy).2
    have c := agree (rep r) (mem_image_of_mem _ (mem_attach rows r))
    exact ⟨a.2.symm.trans (c.1.trans b.2),a.1.symm.trans (c.2.trans b.1)⟩
  · exact card_image_le.trans_eq Finset.card_attach

theorem witnesses :
    (∃ T, Tests G S T ∧ T.card ≤ load G S) ∧
    (∃ U, Tests G (univ \ S) U ∧ U.card ≤ load G S) :=
  ⟨refine_rows G S,transpose_rows G S⟩

end HasseJump.Clique.Search.Probe
