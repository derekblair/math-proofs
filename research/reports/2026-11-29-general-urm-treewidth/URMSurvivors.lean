import URMPinTransport

namespace URMForestLift.Reduction
open Finset Summary.Bits

namespace Output

/-- Read the surviving distinct ranks on the scale of the incoming
scan, before indexing, resizing or canonicalizing the output. -/
def residue {E V : Type} [LinearOrder E] [LinearOrder V] [Fintype E] [Fintype V]
    (b : Finset V) (u : V → ℕ) (w : E → ℕ ×ₗ Bool) (p : E → V × V) : Finset ℕ :=
  (transition p w (fun i => i ∈ (univ : Finset E)) univ b
    (fun x => !(ofLex x).2) (subset_univ _)
    (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)).elim ∅
      (fun c => values b c.tree.edges u w)

structure Projection {b : ℕ} (z : Entry b) (A K : Finset ℕ) : Prop where
  subset : K ⊆ A
  count : pinCount (canonical z.2.2.1) = K.card
  sign : z.2.2.2 = (-1 : ℤ)^(A.card - K.card)

theorem resize_projection {b d : ℕ} (h : b = d) (z : Entry b) (A K : Finset ℕ) :
    Projection (resize h z) A K ↔ Projection z A K := by
  subst d
  rfl

theorem run_projection {E V : Type} [LinearOrder E] [LinearOrder V] [Fintype E] [Fintype V]
    (B b old : Finset V) (hb : b ⊆ B) (ho : b ⊆ old) (d : V → Bool)
    (u : V → ℕ) (w : E → ℕ ×ₗ Bool) (p : E → V × V)
    {z} (hz : runAll B b d u w p old = some z) :
    Projection z (values old univ u w) (residue b u w p) := by
  unfold runAll emit at hz
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hz
  have sub : values b c.tree.edges u w ⊆ values old univ u w :=
    union_subset_union (image_subset_image ho) (image_subset_image (subset_univ _))
  unfold residue
  rw [hc]
  refine ⟨sub,?_,?_⟩
  · exact (canonical_count _).trans (row_count B b c.tree hb d u w)
  · change URMSignedRank.charge (values old univ u w) (values b c.tree.edges u w) =
      (-1 : ℤ)^((values old univ u w).card - (values b c.tree.edges u w).card)
    rw [URMSignedRank.charge,card_sdiff_of_subset sub]

end Output

namespace Summary.Bits
open RowJoin
variable {b n k m j : ℕ}

theorem RowJoin.scan_projection (a d : Fin b → Bool) (u : V b n k → ℕ)
    (w : Fin m → ℕ ×ₗ Bool) (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))
    (sub : terminals n k a ⊆ old) {z} (hz : scanSlots a d u w p old = some z) :
    Output.Projection z (Output.values old univ u w)
      (Output.residue (terminals n k a) u w p) := by
  unfold scanSlots at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  apply (Output.resize_projection _ _ _ _).mpr
  exact Output.run_projection _ _ _ (filter_subset _ _) sub _ _ _ _ hy

namespace RowJoin
variable (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

def remaining := Output.residue (terminals n k s.1) (rank s t c) (weights s t c) (ends s t)

theorem projection {z} (hz : combine s t c = some z) :
    Output.Projection z (leftValues s t c ∪ rightValues s t c) (remaining s t c) := by
  rw [← exposed_values]
  exact scan_projection s.1 (unionCover (decode s) (decode t)) (rank s t c) (weights s t c)
    (ends s t) (terminals n k s.1) (Finset.Subset.refl _) hz

end RowJoin

variable (s : Row b n m)

theorem old_ranks (k : ℕ) :
    Output.values (terminals n k s.1) univ (onBag 0 (vertexRank s)) (segment s) =
      liveRanks s := by
  ext v
  rw [Output.values,mem_union,liveRanks]
  constructor
  · rintro (hit|hit)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hit
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      refine mem_image.mpr ⟨.inl ⟨i,(terminals_mem s.1 i).mp hu⟩,mem_univ _,?_⟩
      simp [onBag,vertexRank,token]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hit
      exact mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl i =>
      left
      exact mem_image.mpr ⟨_,(terminals_mem s.1 i.val).mpr i.property,
        by simp [onBag,vertexRank,token]⟩
    | inr i => exact .inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

namespace Forget
variable (x : Fin b)

def remaining := Output.residue (terminals n 1 (clear x s.1)) (onBag 0 (vertexRank s))
  (segment s) (pairs s x)

theorem projection {z} (hz : branch s x = some z) :
    Output.Projection z (liveRanks s) (remaining s x) := by
  unfold branch at hz
  split at hz
  · rw [← old_ranks s 1]
    refine scan_projection _ _ _ _ _ _ ?_ hz
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    have hi := (terminals_mem _ _).mp hu
    apply (terminals_mem _ _).mpr
    by_cases h : i = x
    · simp [clear,h] at hi
    · simpa [clear,h] using hi
  · contradiction

end Forget

namespace Edge
variable (x y : Fin b) (take : Bool)

def remaining := if Active s x y then
    Output.residue (terminals n 0 s.1) (onBag 0 (vertexRank s))
      (scores s x y take) (pairs s x y)
  else liveRanks s

theorem exposed_ranks (h : Active s x y) :
    Output.values (terminals n 0 s.1) univ (onBag 0 (vertexRank s)) (scores s x y take) =
      liveRanks s := by
  rw [← old_ranks s 0]
  have terminal (i : Fin b) (hi : s.1 i = true) :
      vertexRank s i ∈ (terminals n 0 s.1).image (onBag 0 (vertexRank s)) :=
    mem_image.mpr ⟨_,(terminals_mem s.1 i).mpr hi,by simp [onBag]⟩
  apply Subset.antisymm
  · intro v hv
    rcases mem_union.mp hv with hit|hit
    · exact mem_union_left _ hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp hit
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ _).surjective i
    cases i with
    | inl e =>
      rw [score_old]
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)
    | inr i =>
      rw [Subsingleton.elim i 0,score_new]
      refine mem_union_left _ ?_
      change min (vertexRank s x) (vertexRank s y) ∈ _
      rcases le_total (vertexRank s x) (vertexRank s y) with le|le
      · rw [min_eq_left le]; exact terminal x h.1
      · rw [min_eq_right le]; exact terminal y h.2
  · intro v hv
    rcases mem_union.mp hv with hit|hit
    · exact mem_union_left _ hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp hit
    exact mem_union_right _ (mem_image.mpr
      ⟨_,mem_univ _,congrArg (fun z => (ofLex z).1) (score_old s x y take i)⟩)

theorem projection {z} (hz : branch s x y take = some z) :
    Output.Projection z (liveRanks s) (remaining s x y take) := by
  unfold branch at hz
  by_cases h : Active s x y
  · rw [if_pos h] at hz
    split at hz
    · rw [remaining,if_pos h,← exposed_ranks s x y take h]
      exact scan_projection s.1 _ _ _ _ _ (Finset.Subset.refl _) hz
    · contradiction
  · rw [if_neg h] at hz
    split at hz
    · contradiction
    · cases hz
      rw [remaining,if_neg h]
      exact ⟨Finset.Subset.refl _,(canonical_count s).trans (liveRanks_card s).symm,
        by simp⟩

end Edge
end Summary.Bits
end URMForestLift.Reduction

#print axioms URMForestLift.Reduction.Output.resize_projection
#print axioms URMForestLift.Reduction.Output.run_projection
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.scan_projection
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.projection
#print axioms URMForestLift.Reduction.Summary.Bits.old_ranks
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.projection
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.exposed_ranks
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.projection
