import MathProofs.HasseJump.SignedTransfer

/-! # Transporting prefix counts on retained coordinates

The coordinate order is chosen on the small type and mapped to the
original names. No comparison of two independently chosen orders is
needed. The statements include conflicting tests and invalid indices.
-/

namespace HasseJump.Clique.Active
open Finset SignedDecisions PrefixRank

variable {V W : Type}

def renameArc (name : W → V) (e : W × W) := (name e.1,name e.2)

def renamePrefix (name : W → V) (p : Decisions (W × W)) :=
  p.map fun t => (renameArc name t.1,t.2)

theorem rename_accepts (name : W → V) (p : Decisions (W × W)) (S : Selection V) :
    accepts bit (renamePrefix name p) S ↔ accepts bit p (readback name S) := by
  constructor
  · intro h t ht
    exact h (renameArc name t.1,t.2) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact h a ha

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {R : V → V → Prop} {T : W → W → Prop} [DecidableRel R] [DecidableRel T]
  {w : V × V → ℤ} {v : W × W → ℤ} {name : W → V}
  (h : Set.BijOn (readback name) (↑(winners w R)) (↑(winners v T)))

include h

theorem transfer_count (p : Decisions (W × W)) :
    SignedDecisions.count w R (renamePrefix name p) = SignedDecisions.count v T p := by
  rw [SignedDecisions.count_eq,SignedDecisions.count_eq]
  obtain ⟨maps,one,onto⟩ := h
  refine card_bij (fun S _ => readback name S) ?_ ?_ ?_
  · intro S hs
    obtain ⟨win,ok⟩ := (mem_fiber _ _).mp hs
    exact (mem_fiber _ _).mpr ⟨maps win,(rename_accepts name p S).mp ok⟩
  · intro S hs U hu eq
    exact one ((mem_fiber _ _).mp hs).1 ((mem_fiber _ _).mp hu).1 eq
  · intro U hu
    obtain ⟨win,ok⟩ := (mem_fiber _ _).mp hu
    obtain ⟨S,hs,rfl⟩ := onto win
    exact ⟨S,(mem_fiber _ _).mpr ⟨hs,(rename_accepts name p S).mpr ok⟩,rfl⟩

theorem transfer_rank (S : Selection V) (es : List (W × W)) (p : Decisions (W × W)) :
    PrefixRank.rank bit (SignedDecisions.count w R) S (es.map (renameArc name))
      (renamePrefix name p) =
    PrefixRank.rank bit (SignedDecisions.count v T) (readback name S) es p := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have val : bit (renameArc name e) S = bit e (readback name S) := rfl
    have step (b : Bool) :
        (renameArc name e,b) :: renamePrefix name p = renamePrefix name ((e,b)::p) := rfl
    simp only [List.map_cons,PrefixRank.rank,val,step,ih,transfer_count h]

theorem transfer_unrank (es : List (W × W)) (p : Decisions (W × W)) (i : ℕ) :
    unrank (SignedDecisions.count w R) (es.map (renameArc name)) (renamePrefix name p) i =
      unrank (SignedDecisions.count v T) es p i := by
  induction es generalizing p i with
  | nil => rfl
  | cons e es ih =>
    have step (b : Bool) :
        (renameArc name e,b) :: renamePrefix name p = renamePrefix name ((e,b)::p) := rfl
    simp only [List.map_cons,unrank,step,transfer_count h,ih]

end HasseJump.Clique.Active
