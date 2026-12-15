import MathProofs.TomarPencil.Alignment

/-! The intersection of the two axes in a concentrated pencil gives
one common direction for the marked triples of all three subarrays. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}

namespace TD.Skeleton
variable {T : TD P L}

def Regular (S : T.Skeleton) : Prop :=
  ∀ Y, T.Subarray S.extra Y → S.Rigid Y

def AlignedTriplet (S : T.Skeleton) : Prop :=
  ∃ o ∈ S.axisPts, T.TripletWith S.extra (fun Y => ∀ U ∈ S.cols, S.Straight Y U o)

theorem regular_of_not_rejected {S : T.Skeleton} (h : ¬ S.Rejected) : S.Regular :=
  fun _ A => (live_of_not_rejected h).rigid A

end TD.Skeleton

theorem Axis.straight (F : Axis A) {o : P} (h : o ∈ A.block F.line)
    (Y : Finset P) (c : A.Closed Y) (i : o ∈ Y) (n : ¬ A.block F.line ⊆ Y)
    (U) (hu : U ∈ F.extension.toSkeleton.cols) :
    F.extension.toSkeleton.Straight Y U o := by
  obtain ⟨nu,u⟩ := mem_erase.mp hu
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp ((mem_insert.mp u).resolve_left nu)
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < (F.part Z ∩ Y).card by
    rw [F.three_symbols c n hz]; decide)
  obtain ⟨v,w⟩ := mem_inter.mp t
  obtain ⟨b,s⟩ := mem_sdiff.mp v
  have ne : x ≠ o := fun e => s (e.symm ▸ h)
  obtain ⟨l,⟨hl,j,k⟩,_⟩ := A.join _ (c.sub w) o ne
  have y := c.close l hl (one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨j,w⟩,o,mem_inter.mpr ⟨k,i⟩,ne⟩)
  have z := (F.closed _ hz).close l hl (one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨j,b⟩,o,mem_inter.mpr ⟨k,F.common _ hz h⟩,ne⟩)
  have eq := Arc.meet_eq (F.closed _ hz) c (fun e => n (e ▸ F.common _ hz))
    (A.block_card hl) z y
  have xv := A.mem_block.mpr (show x ∈ A.pts l ∧ x ∈ A.K from ⟨j,c.sub w⟩)
  have ov := A.mem_block.mpr (show o ∈ A.pts l ∧ o ∈ A.K from ⟨k,c.sub i⟩)
  have line : l ∈ F.extension.toSkeleton.bundle (F.part Z) o :=
    mem_filter.mpr ⟨hl,fun e => s (show x ∈ A.block F.line by rw [← show l = F.line from e]; exact xv),ov,x,mem_inter.mpr ⟨xv,v⟩⟩
  refine ⟨h,l,line,(TD.Skeleton.full_iff (S := F.extension.toSkeleton)
    (F.subarray c n) (mem_erase.mpr ⟨nu,u⟩) h line).mpr ?_⟩
  intro a ha
  change a ∈ A.block l
  rw [← eq]
  exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp ha).1).1,(mem_inter.mp ha).2⟩

theorem Pencil.aligned_triplet (D : Pencil A) (h : D.Concentrated) :
    ∃ T : TD P L, ∃ E : T.Extension, E.toSkeleton.AlignedTriplet := by
  obtain ⟨F,G,u,v,n,X,hX,g⟩ := D.second_axis h
  exact ⟨F.design,F.extension,D.o,u,F.crossing_with G u v n hX g (F.straight u)⟩

/-- Removing the cases with a provably missing target is valid even for
the original abstract nonextension problem. -/
def RegularRejected (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, T.Triplet S.extra → S.Regular → S.Rejected

theorem triplets_of_regular (h : RegularRejected P L) : TripletsRejected P L := by
  intro T S t
  by_contra n
  exact n (h T S t (TD.Skeleton.regular_of_not_rejected n))

/-- In the pencil application all three subarrays have a common direction. -/
def AlignedRejected (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.AlignedTriplet → S.Regular → S.Rejected

theorem Pencil.no_concentration (D : Pencil A) (h : AlignedRejected P L) : ¬ D.Concentrated := by
  intro c
  obtain ⟨T,E,a⟩ := D.aligned_triplet c
  have n : ¬ E.toSkeleton.Rejected := fun k => TD.Skeleton.no_extension k E rfl
  exact n (h T _ a (TD.Skeleton.regular_of_not_rejected n))

end TomarPencil
