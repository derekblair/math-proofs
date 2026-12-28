import MathProofs.DyadicRank.MomentPeel

/-! A uniform neighbour sees only copies of the original row.
This is why the second scan suffices, even for long components. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Finset
open MomentIsland (Closed part)
open MomentRediscover (Blocks)
open MomentTrace (rows)
open MomentTwin (Undirected)
open Route (Input)
variable {n : ℕ} {N : Input n} {x y : Fin n}

theorem copy (hx : Uniform N x) (he : (N x).toFinset = (N y).toFinset) :
    Uniform N y := by
  have h (z : Fin n) (hz : z ∈ N y) : z ∈ N x := by
    rw [← List.mem_toFinset,he,List.mem_toFinset]
    exact hz
  exact fun a ha b hb => hx a (h a ha) b (h b hb)

theorem propagate (hu : Undirected N) (hx : colour N x = false) (hy : y ∈ N x) :
    colour N y = false := by
  obtain ⟨ha,hb⟩ := (peel_iff N x).mp hx
  have hc := hb y hy
  exact (peel_iff N y).mpr ⟨hc,fun z hz => copy ha (hc x ((hu x y).mp hy) z hz)⟩

theorem closed (hu : Undirected N) : Closed N (colour N) := by
  intro x y hy
  have h : colour N x = false ↔ colour N y = false :=
    ⟨fun e => propagate hu e hy,fun e => propagate hu e ((hu x y).mp hy)⟩
  cases hx : colour N x <;> cases hz : colour N y <;> simp [hx,hz] at h ⊢

theorem peeled (hu : Undirected N) :
    Blocks (rows (part N (colour N) false) univ univ) := by
  apply MomentIsland.blocks
  intro X hx Y hy a ha hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  have ax := List.mem_toFinset.mp (mem_inter.mp ha).1
  have ay := List.mem_toFinset.mp (mem_inter.mp hb).1
  have u := ((peel_iff N x).mp (mem_filter.mp hx).2).2 a ax
  rw [u x ((hu x a).mp ax) y ((hu y a).mp ay)]

end DyadicRank.MomentPeel
