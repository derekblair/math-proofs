import MathProofs.HasseJump.BagLeafLayoutDonors

/-! # Obtaining the contraction sets from a count of full components

A child keeps the separator and one arbitrary residual component.
Erasing that component loses at most one full component. An injection
from the exceptions into the remaining full components therefore
provides all the contractions, even when the child itself is not full.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Select

variable {n : ℕ} {G H : Fin n → Fin n → Bool} {U I X E : Area n}
  {r x y : Fin n}

theorem live_same (sym : ∀ i j, H i j = H j i) (mr : r ∈ I) (mx : x ∈ liveSide H I r) :
    liveSide H I x = liveSide H I r := by
  have r0 : r ∉ univ \ I := fun h => (mem_sdiff.mp h).2 mr
  have x0 : x ∉ univ \ I := fun h => (mem_sdiff.mp h).2 ((mem_liveSide mr).mp mx).1
  unfold liveSide at mx ⊢
  rw [Guide.growFrom_eq_sideOf r0] at mx
  rw [Guide.growFrom_eq_sideOf x0,Guide.growFrom_eq_sideOf r0]
  exact Guide.sideOf.same sym (mem_sdiff.mpr ⟨mem_univ _,r0⟩) mx

theorem live_apart (sym : ∀ i j, H i j = H j i) (mx : x ∈ I) (my : y ∈ I)
    (ne : liveSide H I x ≠ liveSide H I y) : Disjoint (liveSide H I x) (liveSide H I y) :=
  disjoint_left.mpr fun _ a b => ne ((live_same sym mx a).symm.trans (live_same sym my b))

theorem live_connected (sym : ∀ i j, H i j = H j i) (mr : r ∈ I) :
    ConnectedSet (fun i j => H i j = true) (liveSide H I r) := by
  apply (connectedBit_iff sym).mp
  rw [connectedBit,decide_eq_true_eq]
  intro x mx y my
  have hx := ((mem_liveSide mr).mp mx).1
  have off : x ∉ univ \ I := fun h => (mem_sdiff.mp h).2 hx
  have grown : Guide.Grown H (liveSide H I x) x := (Guide.growFrom_spec off n).1
  rw [live_same sym mr mx] at grown
  refine (mem_liveSide mx).mpr ⟨my,or_iff_not_imp_left.mpr ?_⟩
  exact grown.2 y my

structure Eligible (H : Fin n → Fin n → Bool) (U X E : Area n) : Prop where
  sub : X ⊆ U
  exceptions : E ⊆ X
  clique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ∉ E → y ∉ E → H x y = true
  count : max 2 (E.card+1) ≤ (fullParts H U X).card

def retain (H : Fin n → Fin n → Bool) (U X : Area n) (r : Fin n) :=
  X ∪ liveSide H (U \ X) r

theorem Eligible.reserve (h : Eligible H U X E) (D : Area n) :
    ∃ C : Fin n → Area n, (∀ z ∈ E, C z ∈ (fullParts H U X).erase D) ∧
      ∀ z ∈ E, ∀ w ∈ E, z ≠ w → C z ≠ C w := by
  let A := (fullParts H U X).erase D
  have large := (max_le_iff.mp h.count).2
  have size : Fintype.card ↥E ≤ Fintype.card ↥A := by
    rw [Fintype.card_coe,Fintype.card_coe]
    unfold A
    by_cases m : D ∈ fullParts H U X
    · rw [card_erase_of_mem m]
      omega
    rw [erase_eq_of_notMem m]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let C : Fin n → Area n := fun z => if hz : z ∈ E then (e ⟨z,hz⟩).val else ∅
  have send (z : Fin n) (hz : z ∈ E) : C z = (e ⟨z,hz⟩).val := dite_eq_left hz
  refine ⟨C,fun z hz => (send z hz).symm ▸ (e ⟨z,hz⟩).property,?_⟩
  intro z hz w hw ne same
  rw [send z hz,send w hw] at same
  exact ne (congrArg Subtype.val (e.injective (Subtype.ext same)))

theorem Eligible.donors (h : Eligible H U X E) (sym : ∀ i j, H i j = H j i)
    (mr : r ∈ U \ X) : ∃ C, Donors H U (retain H U X r) X E C := by
  obtain ⟨C,mem,inj⟩ := h.reserve (liveSide H (U \ X) r)
  have part (z : Fin n) (hz : z ∈ E) : ∃ i ∈ U \ X, liveSide H (U \ X) i = C z :=
    mem_image.mp (mem_filter.mp (mem_of_mem_erase (mem z hz))).1
  have away (z : Fin n) (hz : z ∈ E) : Disjoint (C z) (liveSide H (U \ X) r) := by
    obtain ⟨i,mi,eq⟩ := part z hz
    rw [← eq]
    exact live_apart sym mi mr (fun same => (mem_erase.mp (mem z hz)).1 (eq.symm.trans same))
  have sub : retain H U X r ⊆ U :=
    union_subset h.sub (fun _ m => (mem_sdiff.mp ((mem_liveSide mr).mp m).1).1)
  refine ⟨C,sub,subset_union_left,h.exceptions,h.clique,?_,?_,?_,?_,?_⟩
  · intro z hz w hw ne
    obtain ⟨i,mi,ei⟩ := part z hz
    obtain ⟨j,mj,ej⟩ := part w hw
    rw [← ei,← ej]
    exact live_apart sym mi mj (fun same => inj z hz w hw ne (ei.symm.trans (same.trans ej)))
  · intro z hz i hi
    obtain ⟨v,mv,eq⟩ := part z hz
    have iv : i ∈ liveSide H (U \ X) v := eq.symm ▸ hi
    obtain ⟨u,out⟩ := mem_sdiff.mp ((mem_liveSide mv).mp iv).1
    exact mem_sdiff.mpr ⟨u,fun m => disjoint_left.mp (away z hz) hi
      ((mem_union.mp m).resolve_left out)⟩
  · intro z hz
    obtain ⟨i,mi,eq⟩ := part z hz
    rw [← eq]
    exact live_connected sym mi
  · exact fun z hz => (mem_filter.mp (mem_of_mem_erase (mem z hz))).2
  intro z hz i hi j mj edge
  rcases mem_union.mp mj with m | m
  · exact m
  obtain ⟨v,mv,eq⟩ := part z hz
  have iv : i ∈ liveSide H (U \ X) v := eq.symm ▸ hi
  have inside := ((mem_liveSide mv).mp iv).1
  have jin := ((mem_liveSide mr).mp m).1
  have seen : j ∈ liveSide H (U \ X) i := (mem_liveSide inside).mpr ⟨jin,.inr (.edge edge)⟩
  rw [live_same sym mv iv,eq] at seen
  exact (disjoint_left.mp (away z hz) seen m).elim

/-- A path in the split tree. No maps or donor choices are inputs. -/
inductive Piece (G : Fin n → Fin n → Bool) : (Fin n → Fin n → Bool) → Area n → Prop
  | root : Piece G G univ
  | next {H : Fin n → Fin n → Bool} {U X E : Area n} {r : Fin n}
      (earlier : Piece G H U) (cut : Eligible H U X E) (mr : r ∈ U \ X) :
      Piece G (saturate H X) (retain H U X r)

theorem Piece.project (p : Piece G H U) (sym : ∀ i j, G i j = G j i) :
    (∀ i j, H i j = H j i) ∧ ∃ f, Projection G H U f := by
  induction p with
  | root => exact ⟨sym,id,Projection.start G⟩
  | next _ cut mr ih =>
    obtain ⟨s,_,model⟩ := ih
    obtain ⟨_,d⟩ := cut.donors s mr
    exact ⟨saturate_sym s,_,model.comp (d.projection s) d.live⟩

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
