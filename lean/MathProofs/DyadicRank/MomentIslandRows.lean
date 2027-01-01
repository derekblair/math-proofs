import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.MomentRediscoverBlocks

/-! Check the block hypothesis on just the original rows of one
colour. Rows of the other colour become empty in that call and
cannot witness a common column. -/
noncomputable section
namespace DyadicRank.MomentIsland
open Finset
open MomentRediscover (Blocks)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool} {b : Bool}

theorem undirected (hc : Closed N f) (hu : Undirected N) (b : Bool) :
    Undirected (part N f b) := by
  intro x y
  rw [mem_part,mem_part]
  exact ⟨fun h => ⟨(hu x y).mp h.1,(hc x y h.1).symm.trans h.2⟩,
    fun h => ⟨(hu y x).mp h.1,(hc y x h.1).symm.trans h.2⟩⟩

theorem row_of_mem {X : Finset (Fin n)} {a : Fin n}
    (hx : X ∈ MomentTrace.rows (part N f b) univ univ) (ha : a ∈ X) :
    X ∈ MomentTrace.rows N (univ.filter fun x => f x = b) univ := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  have he := ((mem_part N f b x a).mp (List.mem_toFinset.mp (mem_inter.mp ha).1)).2
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩,by rw [part,ite_eq_left he]⟩

theorem blocks (hb : Blocks (MomentTrace.rows N (univ.filter fun x => f x = b) univ)) :
    Blocks (MomentTrace.rows (part N f b) univ univ) := by
  intro X hx Y hy a ha he
  exact hb X (row_of_mem hx ha) Y (row_of_mem hy he) a ha he

end DyadicRank.MomentIsland
