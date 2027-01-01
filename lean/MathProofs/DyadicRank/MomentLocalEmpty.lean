import MathProofs.DyadicRank.MomentLocalDelivery
import MathProofs.DyadicRank.MomentLocalBand

/-! When both endpoint degree tests fail everywhere there are no
surviving occurrences. This also handles duplicated raw entries. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Finset
open Route (Input)
open Cache.Slots.Deferred.Direct (pinDegrees)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N : Input n}

def Low (N : Input n) (p : ℕ) : Prop :=
  ∀ x, (pinDegrees N).outCount x < p ∧ (pinDegrees N).inCount x < p

theorem low_reduced (h : Low N p) (M : ℕ) (w : Rows n p) :
    ∀ x y, y ∉ reduced N M w x := by
  intro x y hy
  have hz := (MomentPrune.mem_prune (MomentPrune.selected N M w) N x y).mp hy
  rcases (MomentPrune.keep_iff _ _ _).mp hz.2 with ⟨hx,_⟩ | ⟨_,hd⟩
  · have he : p ≤ (pinDegrees N).outCount x := (mem_filter.mp (mem_filter.mp hx).1).2
    exact (Nat.not_le_of_lt (h x).1) he
  · have he : p ≤ (pinDegrees N).inCount y := (mem_filter.mp (mem_filter.mp hd).1).2
    exact (Nat.not_le_of_lt (h y).2) he

theorem no_letters (h : ∀ x y, y ∉ N x) (vs : List (Fin n)) : letters N vs = 1 := by
  have hs (s t : Finset (Fin n)) : MomentTrace.rows N s t ⊆ {∅} := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    apply mem_singleton.mpr
    ext y
    simp [h x y]
  refine le_antisymm ?_ (letters_pos N vs)
  unfold letters MomentObstruction.alphabet
  refine (card_le_card (show _ ⊆ ({∅} : Finset (Finset (Fin n))) from ?_)).trans_eq
    (card_singleton _)
  intro z hz
  rcases mem_insert.mp hz with he | he
  · exact mem_singleton.mpr he
  rcases mem_union.mp he with hl | hr
  · exact hs _ _ hl
  · exact hs _ _ hr

theorem no_arcs (h : ∀ x y, y ∉ N x) (d : ℕ) (vs : List (Fin n)) : quiet N d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih => exact ⟨no_letters h vs,ih _,ih _⟩

theorem low_root (o : Order (Fin n)) (h : Low N p) (M : ℕ) (w : Rows n p) :
    root o (reduced N M w) p = 2^depth o :=
  mass_quiet (no_arcs (low_reduced h M w) _ _) _

end DyadicRank.MomentLocal
