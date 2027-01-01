import MathProofs.DyadicRank.MomentJointFindSide
import MathProofs.DyadicRank.MomentJointCount

/-! Reinsert a universal vertex in the first restriction.
Each old neighbour row is extended by the same new coordinate.
Only the row of the universal vertex can add a label. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Finset
open MomentTwin (Undirected)
open Route (Input)
variable {n d : ℕ} {N : Input n} {u x : Fin n} {f : Fin n → Bool}

theorem restore (hu : Universal N u) (hs : Undirected N) (hx : x ≠ u) (hf : f x = false) :
    insert u (puncture N u x).toFinset = (part N u f false x).toFinset := by
  ext y
  by_cases hy : y = u
  · subst y
    have hm := (hs u x).mp (hu x hx)
    simp [mem_part,edge,hx,hf,hm]
  · simp [mem_part,mem_puncture,edge,hx,hy,hf]

theorem extend (hu : Universal N u) (hs : Undirected N) (hc : Closed N u f)
    (hx : x ≠ u) (hf : f x = false) :
    let A := puncture N u
    let P := part N u f false
    MomentTrace.rows P (P x).toFinset univ ⊆
      insert (P u).toFinset ((MomentTrace.rows A (A x).toFinset univ).image (insert u)) := by
  intro A P R hR
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hR
  rw [inter_univ]
  by_cases he : y = u
  · subst y
    exact mem_insert_self _ _
  · have hm := ((mem_part N u f false x y).mp (List.mem_toFinset.mp hy)).1
    have ht := (hc x y hm hx he).symm.trans hf
    have ha : y ∈ (A x).toFinset :=
      List.mem_toFinset.mpr ((mem_puncture N u x y).mpr ⟨hm,hx,he⟩)
    refine mem_insert_of_mem (mem_image.mpr ⟨(A y).toFinset,?_,restore hu hs he ht⟩)
    exact mem_image.mpr ⟨y,ha,by rw [inter_univ]⟩

theorem light_after (hu : Universal N u) (hs : Undirected N) (hc : Closed N u f)
    (hr : ∀ x, f x = false →
      (MomentTrace.rows (puncture N u) (puncture N u x).toFinset univ).card ≤ d) :
    Light (part N u f false) u (d+1) := by
  intro x hx
  by_cases hf : f x = false
  · exact (card_le_card (extend hu hs hc hx hf)).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_image_le.trans (hr x hf))))
  · have he : (part N u f false x).toFinset = ∅ := by
      ext y
      simp [mem_part,edge,hx,hf]
    simp [MomentTrace.rows,he]

end DyadicRank.MomentJoint
